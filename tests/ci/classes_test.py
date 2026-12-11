"""Tests for ci.gate.classes."""

import contextlib
import dataclasses
import io
import json
import pathlib
import tempfile
import unittest
from unittest import mock

from ci.gate import classes
from ci.gate import maintainers
from tests import git_fixture
from tests import stage_fixture

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_OWNERS = frozenset({'owner'})
_BOT = 'helper[bot]'
_MERGE = {
    classes.SEALS: classes.AUTO,
    classes.PROTECTED: classes.OWNER,
    classes.PUBLIC_TEXT: classes.OWNER,
    classes.INDEX: classes.AUTO,
    classes.RECORDS: classes.AUTO,
    classes.SOLUTION: classes.AUTO,
    classes.RESULT: classes.AUTO,
    classes.MODEL: classes.AUTO,
    classes.CODE: classes.AUTO,
}
_POLICY = classes.Policy(
    _MERGE, classes.OWNER, frozenset({_BOT}),
    frozenset({classes.RECORDS, classes.SOLUTION, classes.RESULT}))
_RECORD = json.dumps({'status': 'candidate'})
_RUN = '20261205T100000Z-solver-claude-code-1a1a'


def _policy_text(paper: object = 'owner',
                 bots: object = None,
                 **changes: object) -> str:
    if bots is None:
        bots = {
            'logins': ['Helper[bot]'],
            'auto': ['records', 'solution', 'result']
        }
    return json.dumps({
        'merge': {
            **_MERGE,
            **changes
        },
        'paper': paper,
        'bots': bots
    })


class PolicyTest(unittest.TestCase):
    """The form of the policy."""

    def test_a_policy_names_every_part(self):
        self.assertEqual(classes.parse_policy(_policy_text()), _POLICY)
        found = classes.parse_policy(_policy_text(paper='auto', code='owner'))
        self.assertEqual(found.merge, {**_MERGE, classes.CODE: classes.OWNER})
        self.assertEqual(found.paper, classes.AUTO)

    def test_what_is_no_policy(self):
        merge = dict(_MERGE)
        del merge[classes.CODE]
        keys = 'is not an object with the key "merge" and perhaps'
        whole = json.loads(_policy_text())
        for text, words in (
            ('', 'is not JSON'),
            ('[]', keys),
            ('{}', keys),
            (json.dumps({
                **whole, 'budget': {}
            }), keys),
            (json.dumps({
                'merge': _MERGE,
                'bots': None
            }), 'is not an object with the keys "logins" and "auto"'),
            (json.dumps({
                **whole, 'merge': merge
            }), 'does not name exactly these parts'),
            (_policy_text(other='auto'), 'does not name exactly these parts'),
            (_policy_text(code='maybe'), 'gives "code" neither'),
            (_policy_text(code=True), 'gives "code" neither'),
            (_policy_text(paper='maybe'), 'gives "paper" neither'),
        ):
            with self.subTest(text=text[:40]):
                with self.assertRaisesRegex(classes.PolicyError, words):
                    classes.parse_policy(text)

    def test_what_a_policy_does_not_say_is_the_owners(self):
        found = classes.parse_policy(json.dumps({'merge': _MERGE}))
        self.assertEqual(found, classes.Policy(_MERGE))
        self.assertEqual((found.paper, found.bots),
                         (classes.OWNER, frozenset()))

    def test_the_protected_paths_are_never_given_away(self):
        with self.assertRaisesRegex(classes.PolicyError,
                                    'gives "protected" away'):
            classes.parse_policy(_policy_text(protected='auto'))

    def test_what_a_policy_gives_to_bots(self):
        found = classes.parse_policy(
            _policy_text(bots={
                'logins': [],
                'auto': []
            }))
        self.assertEqual((found.bots, found.bot_parts),
                         (frozenset(), frozenset()))
        for bots, words in (
            ([], 'is not an object with the keys'),
            ({
                'logins': []
            }, 'is not an object with the keys'),
            ({
                'logins': 'helper[bot]',
                'auto': []
            }, 'is no list of different names'),
            ({
                'logins': ['a[bot]', 'a[bot]'],
                'auto': []
            }, 'is no list of different names'),
                # A person's login is none of a bot, and neither is a pattern.
            ({
                'logins': ['helper'],
                'auto': []
            }, 'not the login of one'),
            ({
                'logins': ['*[bot]'],
                'auto': []
            }, 'not the login of one'),
            ({
                'logins': ['app/helper'],
                'auto': []
            }, 'not the login of one'),
        ):
            with self.subTest(bots=bots):
                with self.assertRaisesRegex(classes.PolicyError, words):
                    classes.parse_policy(_policy_text(bots=bots))

    def test_what_is_never_a_bots(self):
        for part in ('code', 'model', 'index', 'seals', 'protected',
                     'public_text', 'other'):
            with self.subTest(part=part):
                with self.assertRaisesRegex(classes.PolicyError,
                                            f'gives "{part}" to the bots'):
                    classes.parse_policy(
                        _policy_text(bots={
                            'logins': [_BOT],
                            'auto': [part]
                        }))

    def test_the_policy_of_the_repository_reads(self):
        policy = classes.load_policy()
        self.assertEqual(sorted(policy.merge), sorted(classes.PARTS))
        self.assertEqual(policy.merge[classes.PROTECTED], classes.OWNER)
        self.assertEqual(
            policy,
            classes.parse_policy((_ROOT / classes.POLICY_PATH).read_text()))

    def test_a_policy_that_is_gone_is_an_error(self):
        with mock.patch.object(classes, '_POLICY_FILE', _ROOT / 'no' / 'file'):
            with self.assertRaisesRegex(classes.PolicyError, 'cannot read'):
                classes.load_policy()


class PartTest(unittest.TestCase):
    """The part that a path belongs to."""

    def test_each_path_has_one_part(self):
        claim_lean = {'lean/LoopGT/Domains/Toy/Claims/Better.lean': 'better'}
        for path, part in (
            ('sealed.lock', classes.SEALS),
            ('ci/gate/classes.py', classes.PROTECTED),
            ('README.md', classes.PUBLIC_TEXT),
            ('LICENSE', classes.PUBLIC_TEXT),
            ('loopgt/website/pages.py', classes.PUBLIC_TEXT),
            ('loopgt_research_papers/framework/paper.pdf', classes.PUBLIC_TEXT),
            ('results/README.md', classes.INDEX),
            ('results/better/runs.json', classes.RECORDS),
            (f'results/better/runs/{_RUN}/run.json', classes.RECORDS),
            ('domains/toy/runs.json', classes.RECORDS),
            ('domains/toy/paper_runs/toy-1201-0000.json', classes.RECORDS),
            ('results/better/claim.md', classes.RESULT),
            ('domains/toy/claims/better.json', classes.RESULT),
            ('lean/LoopGT/Domains/Toy/Claims/Better.lean', classes.RESULT),
            ('lean/LoopGT/Domains/Toy/Claims/Better/Proof.lean',
             classes.RESULT),
            ('results/ratio_lower_2/result.json', classes.SOLUTION),
            ('domains/toy/frontier.md', classes.MODEL),
            ('domains/toy/challenges/worst_ratio.json', classes.MODEL),
            ('lean/LoopGT/Domains/Toy/Setup.lean', classes.MODEL),
            ('lean/LoopGT.lean', classes.MODEL),
            ('loopgt/pipelines/solve.py', classes.CODE),
            ('tests/ci/classes_test.py', classes.CODE),
            ('docs/ci.md', classes.CODE),
            ('agents/prompts/solve_planning.md', classes.CODE),
                # A name that only starts like a public one.
            ('README.md.bak', classes.CODE),
            ('loopgt/website.py', classes.CODE),
        ):
            with self.subTest(path=path):
                self.assertEqual(
                    classes.part_of(path, {'ci/gate/classes.py'}, claim_lean,
                                    {'ratio_lower_2'}), part)

    def test_what_was_protected_comes_before_what_it_is(self):
        # A sealed file of a result, a frozen Setup, a protected document.
        for path in ('results/better/claim.md',
                     'lean/LoopGT/Domains/Toy/Setup.lean', 'README.md'):
            with self.subTest(path=path):
                self.assertEqual(classes.part_of(path, {path}, {}, set()),
                                 classes.PROTECTED)
        # The seal file is a part of its own, protected as it is.
        self.assertEqual(
            classes.part_of('sealed.lock', {'sealed.lock'}, {}, set()),
            classes.SEALS)

    def test_every_part_is_in_the_policy(self):
        self.assertEqual(sorted(classes.PARTS), sorted(_MERGE))
        self.assertTrue(set(classes.REVIEWED) <= set(classes.PARTS))


class _DecideTestCase(git_fixture.GitTestCase):
    """A domain and a tool on main, and the decision on a branch."""

    def setUp(self):
        super().setUp()
        self.base = self.commit(
            {
                'FROZEN': 'core/\n',
                'core/check.py': 'x = 1\n',
                'ci/maintainers.txt': 'owner\n',
                'domains/toy/domain.json': stage_fixture.MANIFEST,
                'domains/toy/frontier.md': '# Open\n',
                'loopgt/tool.py': 'x = 1\n',
                'README.md': 'A project.\n',
            }, 'Start.')

    def decide(self,
               branch: str = 'fix',
               author: str = 'owner',
               policy=None) -> classes.Decision:
        """The decision on what the branch holds since the base."""
        rules = maintainers.rules(branch, author, _OWNERS)
        return classes.decide(self.root, self.base, 'HEAD', rules, _OWNERS,
                              policy or _POLICY)


class DecideTest(_DecideTestCase):
    """Who merges a pull request that is one segment."""

    def test_code_of_a_maintainer_needs_no_person(self):
        self.commit({'loopgt/tool.py': 'x = 2\n', 'docs/tool.md': 'Use it.\n'})
        found = self.decide()
        self.assertEqual(found.who, classes.AUTO)
        self.assertEqual(found.reasons, ())
        self.assertEqual(found.parts,
                         {classes.CODE: ('docs/tool.md', 'loopgt/tool.py')})

    def test_nobody_else_merges_without_the_owner(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        for author in ('outsider', 'loopgt-agent[bot]', ''):
            with self.subTest(author=author):
                found = self.decide(author=author)
                self.assertEqual(found.who, classes.OWNER)
                self.assertEqual(found.reasons,
                                 (f'its author "{author}" is no maintainer',))
        # A login is the same in any case.
        self.assertEqual(self.decide(author='Owner').who, classes.AUTO)

    def test_a_result_that_its_review_left_out_is_the_owners(self):
        file = 'results/better/result.json'
        review = 'results/better/review.md'
        known = 'Text.\n\nSIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n'
        gone = 'the record of its result "better" is gone or does not read'
        for files, said in (
            ({
                file: '{"status": "rejected"}'
            }, 'its result "better" is rejected'),
            ({
                file: '{"review_significance": "KNOWN"}'
            }, 'its result "better" is graded KNOWN'),
                # The record does not say what the review does.
            ({
                file: _RECORD,
                review: known
            }, 'its result "better" is graded KNOWN'),
            ({
                file: 'no JSON'
            }, gone),
            ({
                file: '[]'
            }, gone),
        ):
            self.commit({review: 'None.\n', **files})
            with self.subTest(said=said):
                for author in ('owner', _BOT):
                    found = self.decide(branch='agent/better', author=author)
                    self.assertIn(said, found.reasons)
        self.commit({
            file: _RECORD,
            review: known.replace('KNOWN', 'INCREMENTAL')
        })
        self.assertEqual(self.decide(branch='agent/better').reasons, ())
        self.git('rm', '-q', file)
        self.git('commit', '-q', '-m', 'Delete.')
        self.assertEqual(self.decide(branch='agent/better').reasons, (gone,))

    def test_a_protected_path_is_the_owners(self):
        self.commit({
            'core/check.py': 'x = 2\n',
            'ci/gate/new.py': 'y = 1\n',
            'loopgt/tool.py': 'x = 2\n'
        })
        found = self.decide()
        self.assertEqual(found.who, classes.OWNER)
        self.assertEqual(found.parts[classes.PROTECTED],
                         ('ci/gate/new.py', 'core/check.py'))
        self.assertEqual(found.reasons,
                         ('its part "protected" is the owner\'s by the policy: '
                          'ci/gate/new.py, core/check.py',))

    def test_a_file_that_the_pull_request_freezes_is_new_content(self):
        # Protected at the head only: the list that names it is what the
        # owner decides.
        self.commit({
            'FROZEN': 'core/\ndomains/toy/frontier.md\n',
            'domains/toy/frontier.md': '# Open\n\nOne.\n'
        })
        found = self.decide(branch='agent/toy')
        self.assertEqual(
            found.parts, {
                classes.PROTECTED: ('FROZEN',),
                classes.MODEL: ('domains/toy/frontier.md',)
            })
        self.assertEqual(found.who, classes.OWNER)

    def test_public_text_is_the_owners(self):
        self.commit({
            'README.md': 'Another project.\n',
            'loopgt/website/pages.py': 'x = 1\n'
        })
        found = self.decide()
        self.assertEqual(
            found.reasons,
            ('its part "public_text" is the owner\'s by the policy: '
             'README.md, loopgt/website/pages.py',))

    def test_a_policy_may_give_the_code_to_the_owner(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        found = self.decide(policy=dataclasses.replace(
            _POLICY, merge={
                **_MERGE, classes.CODE: classes.OWNER
            }))
        self.assertEqual(
            found.reasons,
            ('its part "code" is the owner\'s by the policy: loopgt/tool.py',))

    def test_content_needs_a_check_that_holds_it_to_a_review(self):
        self.commit({
            'domains/toy/frontier.md': '# Open\n\nOne.\n',
            'results/better/claim.md': 'A claim.\n',
            'results/better/result.json': _RECORD,
            'loopgt/tool.py': 'x = 2\n'
        })
        # Under the owner's rules nothing does.
        found = self.decide()
        self.assertEqual(found.who, classes.OWNER)
        self.assertEqual(
            found.reasons,
            ('the pull request changes content under the owner\'s rules, '
             'where no check holds it to a review: domains/toy/frontier.md, '
             'results/better/claim.md, results/better/result.json',))
        # Under the strict rules the review gate does.
        found = self.decide(branch='agent/toy-research')
        self.assertEqual(found.who, classes.AUTO)
        self.assertEqual(
            found.parts, {
                classes.RESULT:
                    ('results/better/claim.md', 'results/better/result.json'),
                classes.MODEL: ('domains/toy/frontier.md',),
                classes.CODE: ('loopgt/tool.py',)
            })

    def test_records_and_the_index_need_no_review(self):
        self.commit({
            'results/README.md': '# Results\n',
            'results/better/runs.json': '[]\n',
            f'results/better/runs/{_RUN}/run.json': '{}\n'
        })
        found = self.decide()
        self.assertEqual(found.who, classes.AUTO)
        self.assertEqual(sorted(found.parts), ['index', 'records'])

    def test_a_solution_has_the_same_rules_for_everybody(self):
        self.commit({
            'results/ratio_lower_2/result.json':
                json.dumps({'domain': 'toy'}),
            'domains/toy/claims/ratio_lower_2.json':
                json.dumps({'challenge': 'worst_ratio'}),
            'lean/LoopGT/Domains/Toy/Claims/RatioLower2.lean':
                'theorem x\n',
            'lean/LoopGT/Domains/Toy/Claims/RatioLower2/Proof.lean':
                'x\n'
        })
        found = self.decide()
        self.assertEqual(found.who, classes.AUTO)
        self.assertEqual(len(found.parts[classes.SOLUTION]), 4)
        # A claim beside it is content, as it is alone.
        self.commit({'results/better/claim.md': 'A claim.\n'})
        self.assertEqual(self.decide().who, classes.OWNER)

    def test_a_seal_under_the_owners_rules_is_the_owners(self):
        self.commit({'sealed.lock': stage_fixture.lock()})
        found = self.decide(branch='seal/better')
        self.assertEqual(found.parts, {classes.SEALS: ('sealed.lock',)})
        self.assertEqual(
            found.reasons,
            ('the pull request changes content under the owner\'s rules, '
             'where no check holds it to a review: sealed.lock',))

    def test_a_seal_file_that_does_not_read_protects_everything(self):
        self.base = self.commit({'sealed.lock': 'no JSON\n'})
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        found = self.decide()
        self.assertEqual(found.who, classes.OWNER)
        self.assertEqual(found.parts, {classes.PROTECTED: ('loopgt/tool.py',)})
        self.assertIn('what was protected at its base cannot be read',
                      found.reasons[0])

    def test_nothing_changed_is_nothing_to_place(self):
        found = self.decide()
        self.assertEqual(found.parts, {})
        self.assertEqual(found.reasons,
                         ('it changes no file, so there is nothing to place',))

    def test_many_paths_are_counted(self):
        self.commit({f'core/file{number}.py': 'x\n' for number in range(8)})
        reason, = self.decide().reasons
        self.assertTrue(reason.endswith('core/file4.py and 3 more'), reason)


class BotTest(_DecideTestCase):
    """Who merges the pull request of a bot that the policy names."""

    def test_a_bot_of_the_policy_adds_what_machines_and_reviews_decide(self):
        self.commit({
            'results/better/claim.md': 'A claim.\n',
            'results/better/result.json': _RECORD,
            'results/better/runs.json': '[]\n'
        })
        found = self.decide(branch='agent/better', author=_BOT)
        self.assertEqual((found.who, found.reasons), (classes.AUTO, ()))
        # Under whatever name its branch has, and in any case of its login.
        found = self.decide(branch='fix', author='Helper[bot]')
        self.assertEqual(found.who, classes.AUTO)
        # Another bot's is the owner's.
        found = self.decide(author='other[bot]')
        self.assertEqual(found.reasons,
                         ('its author "other[bot]" is no maintainer',))

    def test_a_bot_sends_no_code_and_no_model_without_the_owner(self):
        self.commit({
            'loopgt/new.py': 'x = 2\n',
            'domains/toy/notes.md': 'One.\n',
            'results/better/result.json': _RECORD
        })
        found = self.decide(branch='agent/better', author=_BOT)
        self.assertEqual(
            found.reasons,
            ('its part "model" is the owner\'s in the pull request of the bot '
             '"helper[bot]": domains/toy/notes.md',
             'its part "code" is the owner\'s in the pull request of the bot '
             '"helper[bot]": loopgt/new.py'))
        # What the policy gives to the owner for everybody is said once.
        self.commit({'loopgt/website/new.py': 'x = 1\n'})
        found = self.decide(branch='agent/better', author=_BOT)
        self.assertEqual(
            len([
                reason for reason in found.reasons
                if 'loopgt/website/new.py' in reason
            ]), 1)

    def test_a_bot_changes_and_deletes_nothing_without_the_owner(self):
        self.base = self.commit({
            'results/old/claim.md': 'A claim.\n',
            'results/old/result.json': _RECORD
        })
        said = ('what it changes or deletes of "main" is the owner\'s in the '
                'pull request of the bot "helper[bot]": results/old/claim.md',)
        self.commit({'results/old/claim.md': 'Another.\n'})
        found = self.decide(branch='agent/old', author=_BOT)
        self.assertEqual(found.reasons, said)
        self.assertEqual(self.decide(branch='agent/old').reasons, ())
        self.git('rm', '-q', 'results/old/claim.md')
        self.git('commit', '-q', '-m', 'Delete.')
        found = self.decide(branch='agent/old', author=_BOT)
        self.assertEqual(found.reasons, said)

    def test_a_bot_adds_what_a_result_has_and_no_other_file(self):
        self.commit({
            'domains/toy/claims/better.json': '{}\n',
            'lean/LoopGT/Domains/Toy/Claims/Better.lean': 'module\n',
            'lean/LoopGT/Domains/Toy/Claims/Better/Proof.lean': 'module\n',
            'results/better/result.json': _RECORD
        })
        found = self.decide(branch='agent/better', author=_BOT)
        self.assertEqual(found.reasons, ())
        odd = ('results/better/Makefile', 'results/better/notes/more.md',
               'results/better/tool.py', 'results/better/x.lean')
        self.commit({path: 'x\n' for path in odd})
        reason, = self.decide(branch='agent/better', author=_BOT).reasons
        self.assertTrue(reason.startswith('what is no file of a result is'))
        for path in odd:
            self.assertIn(path, reason)

    def test_a_solution_without_a_record_is_the_owners(self):
        self.commit(
            {'domains/toy/claims/better.json': '{"challenge": "bound"}\n'})
        found = self.decide(branch='agent/better', author=_BOT)
        self.assertEqual(
            found.reasons,
            ('the record of its result "better" is gone or does not read',))

    def test_a_bot_adds_nothing_that_counts_once_merged(self):
        for record, said in (
            ({
                'status': 'candidate',
                'informal_of': {}
            }, 'its informal result "better" is the owner\'s in'),
            ({
                'status': 'verified'
            }, 'its result "better" is the owner\'s in'),
        ):
            with self.subTest(said=said):
                self.commit({'results/better/result.json': json.dumps(record)})
                reason, = self.decide(branch='agent/better',
                                      author=_BOT).reasons
                self.assertTrue(reason.startswith(said), reason)
                self.assertEqual(self.decide(branch='agent/better').reasons, ())


class StagedTest(stage_fixture.BranchTestCase):
    """Who merges the pull request of a paper."""

    def decide(self, paper: str = classes.AUTO) -> classes.Decision:
        """The decision on the paper's branch."""
        return classes.decide(self.root, self.base, 'HEAD',
                              stage_fixture.rules(), stage_fixture.OWNERS,
                              dataclasses.replace(_POLICY, paper=paper))

    def test_a_whole_paper_is_the_owners_if_the_policy_says_so(self):
        self.stage('research toy:better',
                   {'results/better/result.json': _RECORD})
        self.assertEqual(self.decide().who, classes.AUTO)
        self.assertEqual(
            self.decide(classes.OWNER).reasons,
            ('it is the pull request of a whole paper, which is the '
             'owner\'s by the policy',))

    def test_stages_of_agents_and_of_pipelines_hold_their_content(self):
        self.stage('challenge toy@worst_ratio',
                   {'domains/toy/challenges/worst_ratio.json': '{}\n'})
        self.stage('research toy:better',
                   {'results/better/result.json': _RECORD})
        found = self.decide()
        self.assertEqual(sorted(found.parts), ['model', 'result'])
        self.assertEqual(found.who, classes.AUTO)

    def test_a_manual_stage_is_the_owners_own_work(self):
        self.stage('challenge toy@worst_ratio',
                   {'domains/toy/challenges/worst_ratio.json': '{}\n'})
        self.stage('manual', {
            'domains/toy/frontier.md': '# Open\n',
            'a.txt': 'b\n'
        })
        found = self.decide()
        self.assertEqual(found.who, classes.OWNER)
        self.assertEqual(
            found.reasons,
            ('the stage "manual" changes content under the owner\'s rules, '
             'where no check holds it to a review: domains/toy/frontier.md',))
        # A manual stage of code alone asks for nobody.
        self.git('reset', '-q', '--hard', 'HEAD^')
        self.stage('manual', {'a.txt': 'b\n'})
        self.assertEqual(self.decide().who, classes.AUTO)


class ChangeTest(git_fixture.GitTestCase):
    """A pull request that changes the policy."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({classes.POLICY_PATH: _policy_text()})

    def test_an_unchanged_policy_is_not_checked(self):
        self.commit({'a.txt': 'a\n'})
        self.assertEqual(classes.change_problems(self.root, self.base, 'HEAD'),
                         [])

    def test_a_policy_that_reads_passes(self):
        self.commit({classes.POLICY_PATH: _policy_text(code='owner')})
        self.assertEqual(classes.change_problems(self.root, self.base, 'HEAD'),
                         [])

    def test_a_policy_that_would_not_read_is_refused(self):
        for text, words in ((None, 'is missing'), ('{}', 'is not an object'),
                            (_policy_text(protected='auto'),
                             'gives "protected" away')):
            self.commit({classes.POLICY_PATH: text})
            problems = classes.change_problems(self.root, self.base, 'HEAD')
            self.assertEqual(len(problems), 1, text)
            self.assertIn(words, problems[0])
            self.assertIn('would fail this check for everybody', problems[0])
            self.git('reset', '-q', '--hard', self.base)


class MainTest(git_fixture.GitTestCase):
    """The command of the gate."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            classes.POLICY_PATH: _policy_text(),
            'loopgt/tool.py': 'x = 1\n'
        })

    def run_main(self, *more: str) -> tuple[int, str]:
        """Runs the command on the branch; returns its code and output."""
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = classes.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD', *more
            ])
        return code, out.getvalue()

    def test_it_reports_the_parts_and_who_merges(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        login = sorted(maintainers.load())[0]
        code, text = self.run_main('--branch', 'fix', '--author', login)
        self.assertEqual(code, 0)
        self.assertIn(
            'Class of a pull request under the owner\'s rules, because its '
            'author is a maintainer', text)
        self.assertIn('\n    code: 1 path(s)\n', text)
        self.assertIn(
            f'By {classes.POLICY_PATH} it needs no person to merge it once '
            'its required checks pass', text)

    def test_the_owner_s_reasons_are_listed_and_do_not_fail(self):
        self.commit({'ci/gate/new.py': 'y = 1\n'})
        with tempfile.TemporaryDirectory() as folder:
            summary = pathlib.Path(folder) / 'summary.md'
            code, text = self.run_main('--branch', 'fix', '--author',
                                       'outsider', '--summary', str(summary))
            self.assertEqual(code, 0)
            self.assertIn(
                f'By {classes.POLICY_PATH} the owner merges it, '
                'because\n    its part "protected" is', text)
            self.assertIn('\n    its author "outsider" is no maintainer\n',
                          text)
            self.assertEqual(summary.read_text(),
                             '## Class\n\n```\n' + text + '```\n')

    def test_a_policy_that_would_not_read_fails(self):
        self.commit({classes.POLICY_PATH: '{}\n'})
        code, text = self.run_main('--author', 'outsider')
        self.assertEqual(code, 1)
        self.assertIn(f'FAIL: {classes.POLICY_PATH} is not an object', text)

    def test_a_policy_of_main_that_does_not_read_is_an_error(self):
        with mock.patch.object(classes, '_POLICY_FILE', _ROOT / 'no' / 'file'):
            code, text = self.run_main()
        self.assertEqual(code, 2)
        self.assertIn(f'error: cannot read {classes.POLICY_PATH}', text)


if __name__ == '__main__':
    unittest.main()
