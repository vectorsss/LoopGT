"""Tests for loopgt.bot.github_app."""

import base64
import json
import pathlib
import shutil
import subprocess
import tempfile
import unittest
import urllib.request

from loopgt.bot import github_app

_CONFIG = github_app.AppConfig(app_id=42,
                               slug='example-bot',
                               owner='someone',
                               repository='someone/repo',
                               installation_id=7,
                               bot_user_id=99)


def _decode(part: str) -> dict:
    return json.loads(base64.urlsafe_b64decode(part + '=' * (-len(part) % 4)))


class FakeGitHub:
    """Records requests and answers them from a table."""

    def __init__(self, replies: dict[str, dict]):
        self.replies = replies
        self.requests: list[urllib.request.Request] = []

    def __call__(self, request: urllib.request.Request) -> bytes:
        self.requests.append(request)
        path = request.full_url.removeprefix(github_app.API)
        return json.dumps(
            self.replies[f'{request.get_method()} {path}']).encode()


def _fake_signer(key: pathlib.Path, data: bytes) -> bytes:
    del key  # Unused.
    return b'signature-of-' + data[:4]


class TempDirTestCase(unittest.TestCase):
    """A test case with a bot directory and a repository root."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.base = pathlib.Path(temp_dir.name)
        self.root = self.base / 'repo'
        self.root.mkdir()
        self.directory = self.base / 'bot'


class ConfigTest(TempDirTestCase):
    """Loading the configuration and guarding the key."""

    def test_round_trip_and_key_mode(self):
        github_app.save_config(self.directory, _CONFIG)
        key = github_app.save_key(self.directory, 'PEM')
        self.assertEqual(key.stat().st_mode & 0o777, 0o600)
        self.assertEqual(github_app.load(self.directory, self.root), _CONFIG)

    def test_key_is_never_overwritten(self):
        github_app.save_key(self.directory, 'PEM')
        with self.assertRaises(FileExistsError):
            github_app.save_key(self.directory, 'OTHER')

    def test_readable_key_is_refused(self):
        github_app.save_config(self.directory, _CONFIG)
        github_app.save_key(self.directory, 'PEM').chmod(0o644)
        with self.assertRaisesRegex(github_app.BotError, 'chmod 600'):
            github_app.load(self.directory, self.root)

    def test_key_inside_the_repository_is_refused(self):
        inside = self.root / 'bot'
        github_app.save_config(inside, _CONFIG)
        github_app.save_key(inside, 'PEM')
        with self.assertRaisesRegex(github_app.BotError, 'inside the repo'):
            github_app.load(inside, self.root)

    def test_missing_files_are_reported(self):
        with self.assertRaises(github_app.BotError):
            github_app.load(self.directory, self.root)

    def test_bot_dir_prefers_the_variable(self):
        self.assertEqual(
            github_app.bot_dir({
                'LOOPGT_BOT_DIR': '/x/bot',
                'XDG_CONFIG_HOME': '/y'
            }), pathlib.Path('/x/bot'))
        self.assertEqual(github_app.bot_dir({'XDG_CONFIG_HOME': '/y'}),
                         pathlib.Path('/y/loopgt/bot'))

    def test_login_and_email(self):
        self.assertEqual(_CONFIG.login, 'example-bot[bot]')
        self.assertEqual(_CONFIG.email,
                         '99+example-bot[bot]@users.noreply.github.com')


class JwtTest(TempDirTestCase):
    """The App's JSON Web Token."""

    def test_claims(self):
        token = github_app.make_jwt(42,
                                    self.base / 'key.pem',
                                    now=1000,
                                    signer=_fake_signer)
        header, payload, _ = token.split('.')
        self.assertEqual(_decode(header), {'alg': 'RS256', 'typ': 'JWT'})
        self.assertEqual(_decode(payload), {
            'iat': 940,
            'exp': 1480,
            'iss': '42'
        })

    @unittest.skipUnless(shutil.which('openssl'), 'openssl is not installed')
    def test_openssl_signature_verifies(self):
        key = self.base / 'key.pem'
        public = self.base / 'public.pem'
        subprocess.run(['openssl', 'genrsa', '-out',
                        str(key), '2048'],
                       check=True,
                       capture_output=True)
        subprocess.run(
            ['openssl', 'rsa', '-in',
             str(key), '-pubout', '-out',
             str(public)],
            check=True,
            capture_output=True)
        token = github_app.make_jwt(42, key)
        signing_input, signature = token.rsplit('.', 1)
        signature_file = self.base / 'signature'
        signature_file.write_bytes(
            base64.urlsafe_b64decode(signature + '=' * (-len(signature) % 4)))
        verified = subprocess.run([
            'openssl', 'dgst', '-sha256', '-verify',
            str(public), '-signature',
            str(signature_file)
        ],
                                  input=signing_input.encode(),
                                  capture_output=True,
                                  check=False)
        self.assertEqual(verified.returncode, 0, verified.stdout)


class ApiTest(unittest.TestCase):
    """Requests to GitHub, against a fake."""

    def test_installation_token_is_scoped_to_the_repository(self):
        github = FakeGitHub({
            'POST /app/installations/7/access_tokens': {
                'token': 'ghs_x',
                'expires_at': 'later'
            }
        })
        reply = github_app.installation_token(_CONFIG,
                                              pathlib.Path('key.pem'),
                                              opener=github,
                                              signer=_fake_signer)
        self.assertEqual(reply['token'], 'ghs_x')
        request = github.requests[0]
        self.assertTrue(
            request.get_header('Authorization').startswith('Bearer '))
        self.assertEqual(json.loads(request.data), {'repositories': ['repo']})

    def test_installation_token_needs_an_installation(self):
        config = github_app.AppConfig(app_id=1, slug='s', owner='o')
        with self.assertRaisesRegex(github_app.BotError, 'bot install'):
            github_app.installation_token(config, pathlib.Path('k'))

    def test_find_installation_fills_in_ids(self):
        github = FakeGitHub({
            'GET /repos/someone/repo/installation': {
                'id': 7,
                'permissions': {
                    'contents': 'write',
                    'metadata': 'read'
                }
            },
            'GET /users/example-bot%5Bbot%5D': {
                'id': 99
            },
        })
        bare = github_app.AppConfig(app_id=42,
                                    slug='example-bot',
                                    owner='someone')
        found = github_app.find_installation(bare,
                                             pathlib.Path('k'),
                                             'someone/repo',
                                             opener=github,
                                             signer=_fake_signer)
        self.assertEqual(found, _CONFIG)

    def test_find_installation_refuses_admin_or_workflows(self):
        github = FakeGitHub({
            'GET /repos/someone/repo/installation': {
                'id': 7,
                'permissions': {
                    'workflows': 'write'
                }
            }
        })
        with self.assertRaisesRegex(github_app.BotError, 'workflows'):
            github_app.find_installation(_CONFIG,
                                         pathlib.Path('k'),
                                         'someone/repo',
                                         opener=github,
                                         signer=_fake_signer)

    def test_manifest_asks_for_no_admin_and_no_workflows(self):
        app = github_app.manifest('n', 'https://github.com/o/r',
                                  'http://127.0.0.1:1/callback')
        self.assertFalse(
            set(app['default_permissions']) & github_app.FORBIDDEN_PERMISSIONS)
        self.assertFalse(app['public'])
        page = github_app.manifest_page('https://github.com/settings/apps/new',
                                        app)
        self.assertIn('name="manifest"', page)
        self.assertNotIn('"redirect_url"', page.split('<pre>')[0])


class CredentialTest(unittest.TestCase):
    """The git credential helper."""

    def test_answers_for_github_over_https(self):
        reply = github_app.credential_reply(
            'protocol=https\nhost=github.com\npath=o/r.git\n\n',
            lambda: 'ghs_x')
        self.assertEqual(reply, 'username=x-access-token\npassword=ghs_x\n')

    def test_stays_silent_for_other_hosts(self):
        for request in ('protocol=https\nhost=example.com\n',
                        'protocol=http\nhost=github.com\n'):
            self.assertEqual(
                github_app.credential_reply(request, lambda: 'ghs_x'), '')


class EnvironmentTest(TempDirTestCase):
    """The environment of a bot run."""

    def _prepare(self, environ: dict[str, str]) -> dict[str, str]:
        return github_app.prepare_environment(self.root, self.base / 'run',
                                              self.directory, _CONFIG, environ,
                                              '/usr/bin/python3', '/opt/bin/gh')

    def test_owner_tokens_are_removed_and_identity_set(self):
        env = self._prepare({
            'PATH': '/usr/bin',
            'GH_TOKEN': 'owner',
            'GITHUB_TOKEN': 'owner',
            'HOME': '/home/x'
        })
        self.assertNotIn('GH_TOKEN', env)
        self.assertNotIn('GITHUB_TOKEN', env)
        self.assertEqual(env['HOME'], '/home/x')
        self.assertEqual(env['GIT_AUTHOR_NAME'], 'example-bot[bot]')
        self.assertEqual(env['GIT_COMMITTER_EMAIL'], _CONFIG.email)
        self.assertTrue(env['PATH'].startswith(str(self.base / 'run/bot/bin')))
        self.assertEqual(env['GIT_CONFIG_VALUE_0'], '')
        self.assertIn('-m loopgt bot credential', env['GIT_CONFIG_VALUE_1'])
        self.assertEqual(env['GIT_CONFIG_GLOBAL'],
                         str(self.base / 'run/bot/gitconfig'))

    def test_no_token_in_environment_or_files(self):
        env = self._prepare({'PATH': '/usr/bin'})
        self.assertFalse(any('ghs_' in value for value in env.values()))
        wrapper = (self.base / 'run/bot/bin/gh').read_text()
        self.assertIn('bot token', wrapper)
        self.assertIn("exec /opt/bin/gh", wrapper)
        self.assertEqual((self.base / 'run/bot/gitconfig').read_text(), '')

    def test_inherited_bot_environment_is_recognised(self):
        env = self._prepare({'PATH': '/usr/bin'})
        self.assertEqual(github_app.inherited_problems(env, self.base, _CONFIG),
                         [])
        self.assertEqual(
            github_app.inherited_problems(env, self.base / 'elsewhere',
                                          _CONFIG),
            [
                'GIT_CONFIG_GLOBAL is not the git configuration of a bot run '
                f'in {self.base / "elsewhere"}'
            ])
        changed = {**env, 'GIT_AUTHOR_NAME': 'someone', 'GH_TOKEN': 'owner'}
        self.assertEqual(
            github_app.inherited_problems(changed, self.base, _CONFIG),
            ['GH_TOKEN is set', 'GIT_AUTHOR_NAME differs from a bot run'])
        self.assertIn('GIT_CONFIG_VALUE_1 is not the bot credential helper',
                      github_app.inherited_problems({}, self.base, _CONFIG))

    def test_pure_environment_writes_nothing(self):
        github_app.bot_environment(self.root, self.base / 'run', self.directory,
                                   _CONFIG, {}, 'python3')
        self.assertFalse((self.base / 'run').exists())

    @unittest.skipUnless(shutil.which('git'), 'git is not installed')
    def test_git_sees_only_the_bot(self):
        env = self._prepare({'PATH': '/usr/bin:/bin', 'HOME': str(self.base)})
        (self.base /
         '.gitconfig').write_text('[credential]\n\thelper = owner-keychain\n')
        helpers = subprocess.run(
            ['git', 'config', '--get-all', 'credential.helper'],
            cwd=self.base,
            env=env,
            capture_output=True,
            text=True,
            check=True).stdout.splitlines()
        self.assertEqual(helpers[0], '')
        self.assertIn('bot credential', helpers[-1])
        self.assertNotIn('owner-keychain', helpers)


if __name__ == '__main__':
    unittest.main()
