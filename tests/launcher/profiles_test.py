"""Tests for loopgt.launcher.profiles and the --profile flag."""

import contextlib
import io
import json
import pathlib
import unittest

from loopgt import cli
from loopgt.launcher import profiles
from tests import fake_repo

_ROLES = {'prover', 'reviewer', 'solver'}


def _write(root: pathlib.Path, table: object) -> None:
    (root / 'agents').mkdir(exist_ok=True)
    (root / profiles.PROFILES_FILE).write_text(json.dumps(table))


def _profile(**fields) -> dict:
    return {'profiles': {'small': fields}}


class LoadTest(fake_repo.TestCase):
    """Reading agents/profiles.json."""

    def test_no_file_has_no_profiles(self):
        (self.root / profiles.PROFILES_FILE).unlink(missing_ok=True)
        self.assertEqual(profiles.load(self.root, _ROLES), {})

    def test_a_profile_is_read(self):
        _write(
            self.root,
            _profile(description='Small.',
                     options={'solvers': 1},
                     environment={'LOOPGT_EFFORT_PROVER': 'medium'},
                     models={'claude-code': {
                         'prover': 'claude-sonnet-5-5'
                     }}))
        found = profiles.find(self.root, 'small', _ROLES)
        self.assertEqual(found.options, {'solvers': 1})
        self.assertEqual(found.models,
                         {'claude-code': {
                             'prover': 'claude-sonnet-5-5'
                         }})

    def test_unknown_profile(self):
        _write(self.root, _profile())
        with self.assertRaisesRegex(profiles.ProfileError,
                                    'no profile "big".*there are: small'):
            profiles.find(self.root, 'big', _ROLES)

    def test_malformed_profiles_are_refused(self):
        cases = {
            'unknown keys':
                _profile(colour='red'),
            '"options" is an object':
                _profile(options={'deliver': 'pr'}),
            'not a setting a profile may set':
                _profile(environment={'LOOPGT_API_KEY': 'secret'}),
            'not a setting':
                _profile(environment={'LOOPGT_BASE_URL': 'https://example.com'}
                        ),
            'not a setting ':
                _profile(environment={'LOOPGT_PERMISSION': 'unrestricted'}),
            ' not a setting':
                _profile(environment={'LOOPGT_MODEL_WIZARD': 'x'}),
            '"models" maps':
                _profile(models={'claude-code': {
                    'wizard': 'x'
                }}),
        }
        for message, table in cases.items():
            with self.subTest(message=message):
                _write(self.root, table)
                with self.assertRaisesRegex(profiles.ProfileError,
                                            message.strip()):
                    profiles.load(self.root, _ROLES)

    def test_the_profiles_of_the_repository(self):
        root = pathlib.Path(__file__).resolve().parents[2]
        roles = {path.stem for path in (root / 'agents' / 'roles').glob('*.md')}
        found = profiles.load(root, roles)
        self.assertEqual(sorted(found), ['deep', 'full', 'lite', 'standard'])
        self.assertEqual(profiles.default(root), 'standard')
        self.assertEqual(found['full'].options, {})
        # Only the small plan goes without a planner; one question in depth
        # has more Solvers than they are directions, so every round has one.
        self.assertEqual(
            {
                name for name, profile in found.items()
                if profile.options.get('planning') is False
            }, {'lite'})
        self.assertEqual(found['deep'].options['challenges'], 1)
        self.assertGreater(found['deep'].options['solvers'], 2)
        # Only one question in depth has rounds enough for an Advisor.
        self.assertEqual(
            {
                name for name, profile in found.items()
                if profile.options.get('advisor')
            }, {'deep'})
        # Every profile has a second Reviewer, on another model than the
        # Reviewer, whose runs record claude-opus-5-5.
        for profile in found.values():
            self.assertEqual(
                profile.environment['LOOPGT_BACKEND_SECOND_REVIEWER'],
                'claude-code')
            self.assertNotIn(
                profile.environment['LOOPGT_MODEL_SECOND_REVIEWER'],
                ('', 'claude-opus-5-5'))
        # The Reviewers keep the model that the operator sets.
        for profile in found.values():
            for by_role in profile.models.values():
                self.assertFalse({'reviewer', 'setup_reviewer'} & set(by_role))
        self.assertLess(found['lite'].options['challenges'],
                        found['standard'].options['challenges'])

    def test_the_shared_environment_is_under_each_profile(self):
        _write(
            self.root, {
                'environment': {
                    'LOOPGT_BACKEND_SECOND_REVIEWER': 'claude-code',
                    'LOOPGT_EFFORT_SECOND_REVIEWER': 'high'
                },
                'profiles': {
                    'small': {
                        'environment': {
                            'LOOPGT_EFFORT_SECOND_REVIEWER': 'medium'
                        }
                    },
                    'full': {}
                }
            })
        found = profiles.load(self.root, _ROLES)
        self.assertEqual(
            found['small'].environment, {
                'LOOPGT_BACKEND_SECOND_REVIEWER': 'claude-code',
                'LOOPGT_EFFORT_SECOND_REVIEWER': 'medium'
            })
        self.assertEqual(
            found['full'].environment['LOOPGT_EFFORT_SECOND_'
                                      'REVIEWER'], 'high')
        _write(
            self.root, {
                'environment': {
                    'LOOPGT_API_KEY_SECOND_REVIEWER': 'secret'
                },
                'profiles': {}
            })
        with self.assertRaisesRegex(profiles.ProfileError,
                                    'not a setting a profile may set'):
            profiles.load(self.root, _ROLES)

    def test_a_default_that_is_no_name(self):
        _write(self.root, {'default': 3, 'profiles': {}})
        with self.assertRaisesRegex(profiles.ProfileError, 'is not a name'):
            profiles.default(self.root)


class EnvironmentTest(unittest.TestCase):
    """What a profile adds to the environment."""

    _LITE = profiles.Profile(name='lite',
                             description='',
                             options={},
                             environment={'LOOPGT_EFFORT_PROVER': 'medium'},
                             models={
                                 'claude-code': {
                                     'prover': 'claude-sonnet-5-5',
                                     'solver': 'claude-sonnet-5-5'
                                 }
                             })

    def _added(self, environ):
        return profiles.environment(self._LITE, environ, _ROLES)

    def test_settings_that_are_not_set_are_added(self):
        self.assertEqual(
            self._added({'LOOPGT_BACKEND': 'claude-code'}), {
                'LOOPGT_EFFORT_PROVER': 'medium',
                'LOOPGT_MODEL_PROVER': 'claude-sonnet-5-5',
                'LOOPGT_MODEL_SOLVER': 'claude-sonnet-5-5'
            })

    def test_a_setting_that_is_set_stays(self):
        added = self._added({
            'LOOPGT_BACKEND': 'claude-code',
            'LOOPGT_EFFORT_PROVER': 'high',
            'LOOPGT_MODEL_SOLVER': 'claude-opus-5-5'
        })
        self.assertEqual(added, {'LOOPGT_MODEL_PROVER': 'claude-sonnet-5-5'})

    def test_a_model_goes_only_to_its_backend(self):
        added = self._added({
            'LOOPGT_BACKEND': 'claude-code',
            'LOOPGT_BACKEND_SOLVER': 'codex'
        })
        self.assertNotIn('LOOPGT_MODEL_SOLVER', added)
        self.assertEqual(added['LOOPGT_MODEL_PROVER'], 'claude-sonnet-5-5')

    def test_no_model_without_a_backend(self):
        self.assertEqual(self._added({}), {'LOOPGT_EFFORT_PROVER': 'medium'})

    def test_a_model_goes_with_the_backend_of_the_profile(self):
        second = profiles.Profile(
            name='standard',
            description='',
            options={},
            environment={
                'LOOPGT_BACKEND_SECOND_REVIEWER': 'claude-code',
                'LOOPGT_MODEL_SECOND_REVIEWER': 'claude-fable-5-2',
                'LOOPGT_EFFORT_SECOND_REVIEWER': 'max'
            },
            models={})
        self.assertEqual(profiles.environment(second, {}, _ROLES),
                         second.environment)
        # Another backend set for the second Reviewer gets none of them.
        self.assertEqual(
            profiles.environment(second,
                                 {'LOOPGT_BACKEND_SECOND_REVIEWER': 'codex'},
                                 _ROLES), {})
        self.assertEqual(
            profiles.environment(
                second, {'LOOPGT_BACKEND_SECOND_REVIEWER': 'claude-code'},
                _ROLES), {
                    'LOOPGT_MODEL_SECOND_REVIEWER': 'claude-fable-5-2',
                    'LOOPGT_EFFORT_SECOND_REVIEWER': 'max'
                })


class FlagTest(fake_repo.TestCase):
    """--profile and LOOPGT_PROFILE on the command line."""

    def setUp(self):
        super().setUp()
        _write(
            self.root,
            _profile(options={
                'solvers': 1,
                'solve_rounds': 1,
                'challenges': 2,
                'wait_on_limit': 12
            },
                     environment={'LOOPGT_EFFORT_SOLVER': 'medium'}))

    def _parse(self, argv, environ):
        args = cli._build_parser()[0].parse_args(argv)  # pylint: disable=protected-access
        with contextlib.redirect_stderr(io.StringIO()) as said:
            parsed = cli.with_profile(argv, args, self.root, environ)
        return parsed, said.getvalue()

    def test_the_profile_gives_the_defaults(self):
        environ = {}
        args, said = self._parse(
            ['auto-paper', 'toy', '--profile', 'small', '--solvers', '3'],
            environ)
        self.assertEqual((args.solvers, args.solve_rounds, args.challenges,
                          args.wait_on_limit), (3, 1, 2, 12))
        self.assertEqual(environ, {'LOOPGT_EFFORT_SOLVER': 'medium'})
        self.assertIn('profile small: ', said)
        self.assertNotIn('--solvers', said)

    def test_a_flag_given_with_its_value_stays(self):
        args, _ = self._parse(
            ['auto-paper', 'toy', '--profile', 'small', '--challenges=all'], {})
        self.assertIsNone(args.challenges)

    def test_a_switch_of_the_profile_is_a_default_too(self):
        table = json.loads((self.root / profiles.PROFILES_FILE).read_text())
        table['profiles']['small']['options']['planning'] = False
        _write(self.root, table)
        for command in (['auto-solve', 'toy@q'], ['auto-paper', 'toy']):
            with self.subTest(command=command):
                args, said = self._parse([*command, '--profile', 'small'], {})
                self.assertFalse(args.planning)
                self.assertIn('--no-planning;', said)
                # Given on the command line, either way, it stays.
                args, said = self._parse(
                    [*command, '--profile', 'small', '--planning'], {})
                self.assertTrue(args.planning)
                self.assertNotIn('planning', said)
        args, _ = self._parse(
            ['auto-solve', 'toy@q', '--profile', 'small', '--no-planning'], {})
        self.assertFalse(args.planning)

    def test_the_advisor_is_a_switch_that_is_off_by_default(self):
        for command in (['auto-solve', 'toy@q'], ['auto-paper', 'toy']):
            with self.subTest(command=command):
                args, _ = self._parse([*command, '--profile', 'small'], {})
                self.assertFalse(args.advisor)
                args, _ = self._parse([*command, '--advisor'], {})
                self.assertTrue(args.advisor)
        table = json.loads((self.root / profiles.PROFILES_FILE).read_text())
        table['profiles']['small']['options']['advisor'] = True
        _write(self.root, table)
        args, said = self._parse(['auto-solve', 'toy@q', '--profile', 'small'],
                                 {})
        self.assertTrue(args.advisor)
        self.assertIn('--advisor;', said)
        args, _ = self._parse(
            ['auto-solve', 'toy@q', '--profile', 'small', '--no-advisor'], {})
        self.assertFalse(args.advisor)
        # A paper takes the profile's too.
        args, said = self._parse(['auto-paper', 'toy', '--profile', 'small'],
                                 {})
        self.assertTrue(args.advisor)
        self.assertIn('--advisor;', said)

    def test_planning_is_on_without_a_profile_that_says_otherwise(self):
        for command in (['auto-solve', 'toy@q'], ['auto-paper', 'toy']):
            with self.subTest(command=command):
                args, _ = self._parse([*command, '--profile', 'small'], {})
                self.assertTrue(args.planning)

    def test_auto_solve_takes_the_rounds_of_solvers(self):
        args, _ = self._parse(['auto-solve', 'toy@q', '--profile', 'small'], {})
        self.assertEqual((args.solvers, args.rounds), (1, 1))

    def test_the_environment_names_the_profile(self):
        args, _ = self._parse(['auto-solve', 'toy@q'],
                              {profiles.ENV_NAME: 'small'})
        self.assertEqual(args.rounds, 1)

    def test_no_profile_changes_nothing(self):
        environ = {}
        args, said = self._parse(['auto-solve', 'toy@q'], environ)
        self.assertEqual((args.rounds, environ, said),
                         (cli.pipelines.solve.DEFAULT_ROUNDS, {}, ''))

    def test_the_default_profile(self):
        table = json.loads((self.root / profiles.PROFILES_FILE).read_text())
        table['default'] = 'small'
        table['profiles']['everything'] = {}
        _write(self.root, table)
        args, said = self._parse(['auto-solve', 'toy@q'], {})
        self.assertEqual(args.rounds, 1)
        self.assertIn('profile small', said)
        args, _ = self._parse(
            ['auto-solve', 'toy@q', '--profile', 'everything'], {})
        self.assertEqual(args.rounds, cli.pipelines.solve.DEFAULT_ROUNDS)

    def test_a_command_without_profiles_ignores_the_variable(self):
        args, said = self._parse(['status'], {profiles.ENV_NAME: 'small'})
        self.assertFalse(hasattr(args, 'profile'))
        self.assertEqual(said, '')


if __name__ == '__main__':
    unittest.main()
