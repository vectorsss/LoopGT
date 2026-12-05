"""Tests for the shape of a pipeline's stage (``ci.gate.stages``)."""

import datetime
import fractions
import json
import os
import pathlib
import subprocess
import sys
import unittest

from loopgt.core import challenges
from loopgt.core import solutions
from loopgt.pipelines import paper_record
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import questions
from loopgt.records import run_files
from loopgt.records import unit_runs
from ci.gate import protected
from ci.gate import stages
from tests import stage_fixture

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_FRONTIER = 'domains/toy/frontier.md'
_REGISTER = 'domains/toy/questions.json'
_PARTS = {label: 'Some text.' for label in frontier.PARTS}
_adds_section = stages._adds_section  # pylint: disable=protected-access


def _reduction(hypothesis: str) -> dict[str, str]:
    """The claim file of a reduction that assumes a question's challenge."""
    solution = solutions.Solution('toy',
                                  f'worst_ratio_lower_2_assuming_{hypothesis}',
                                  'worst_ratio', challenges.SIDES[0],
                                  fractions.Fraction(2), None, hypothesis)
    return {
        solutions.json_file('toy', solution.claim):
            solutions.claim_text(solution)
    }


def _listed(*ids: str) -> tuple[str, str]:
    """Returns a list of open questions and its register, as their files.

    Args:
        *ids: The ids of the questions, which get the numbers from 1 on.
    """
    text, register = '', {}
    for number, name in enumerate(ids, 1):
        text = frontier.with_question(text, f'The question {name}', {
            **_PARTS, 'Id': f'`{name}`'
        }, 'Open questions on `toy`')
        register[name] = {
            'number': number,
            'title': f'The question {name}',
            'listed': datetime.date(2026, 12, 1).isoformat(),
            'status': questions.OPEN,
        }
    return text, questions.dump(register)


class _ShapeTestCase(stage_fixture.BranchTestCase):
    """The branch of a paper, and what its last stage may not do."""

    def _refused(self, line: str, *paths: str) -> list[str]:
        """Merges a stage that adds the paths; returns those it may not."""
        self.stage(
            line, {
                path:
                    f'{stage_fixture.MANIFEST}\n'
                    if path.endswith('domain.json') else 'x\n' for path in paths
            })
        found = [
            problem.split(' changes ')[1].split(',')[0]
            for problem in self.problems('which its pipeline does not write')
        ]
        self.git('reset', '-q', '--hard', 'HEAD^')
        return found

    def _shared(self) -> list[str]:
        """Returns the units that share the Lean files of the last stage's."""
        return [
            problem.split('are also those of ')[1].split(':')[0]
            for problem in self.problems('names a unit whose Lean files')
        ]


class ShapeTest(_ShapeTestCase):
    """A pipeline's stage changes only what its pipeline writes."""

    def test_the_stage_of_a_setup(self):
        allowed = ('domains/toy/domain.json', 'domains/toy/checkers.py',
                   'domains/toy/fixtures/valid/one.json',
                   'domains/toy/sources.json', 'domains/toy/runs.json',
                   'domains/toy/setup_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'lean/LoopGT/Domains/Toy/Proofs.lean',
                   'lean/LoopGT/Domains/Toy/Lemmas/One.lean',
                   'lean/LoopGT/Domains/Toy.lean', 'lean/LoopGT.lean',
                   'sealed.lock', 'results/README.md')
        refused = ('domains/toy/frontier.md', 'domains/toy/questions.json',
                   'domains/toy/challenges/q.json', 'domains/toy/claims/c.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Q.lean',
                   'lean/LoopGT/Domains/Toy/Claims/C.lean',
                   'domains/other/domain.json',
                   'lean/LoopGT/Domains/Other/Setup.lean',
                   'lean/LoopGT/Core.lean', 'README.md',
                   'results/c/result.json')
        self.assertEqual(self._refused('setup toy', *allowed), [])
        self.assertEqual(sorted(self._refused('setup toy', *refused)),
                         sorted(refused))

    def test_a_setup_does_not_choose_its_lean_directory(self):
        # The manifest is the stage's own file, so its word is not taken:
        # only the module of the layout gives a Lean directory.
        for module, path in (
            ('LoopGT.Domains.Other', 'lean/LoopGT/Domains/Other/Setup.lean'),
            ('LoopGT.Domains', 'lean/LoopGT/Domains/Other/Claims/C.lean'),
            ('LoopGT', 'lean/LoopGT/Core.lean'),
            (5, 'lean/LoopGT/Domains/Toy/Setup.lean'),
        ):
            with self.subTest(module=module):
                manifest = json.dumps({
                    **json.loads(stage_fixture.MANIFEST), 'lean_module': module
                })
                self.stage('setup toy', {
                    'domains/toy/domain.json': manifest,
                    path: 'x\n'
                })
                self.assertEqual(len(self.problems(f'changes {path}')), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')
        self.stage(
            'setup toy', {
                'domains/toy/domain.json': 'not JSON',
                'lean/LoopGT/Domains/Toy/Setup.lean': 'x\n'
            })
        self.assertEqual(len(self.problems('changes lean/LoopGT/Domains')), 1)

    def test_a_stage_of_a_pack_without_a_manifest_has_no_lean_files(self):
        self.assertEqual(
            self._refused('setup other',
                          'lean/LoopGT/Domains/Other/Setup.lean'),
            ['lean/LoopGT/Domains/Other/Setup.lean'])
        self.assertEqual(
            self._refused('challenge other@q',
                          'lean/LoopGT/Domains/Other/Challenges/Q.lean'),
            ['lean/LoopGT/Domains/Other/Challenges/Q.lean'])

    def test_the_stage_of_a_challenge(self):
        allowed = ('domains/toy/challenges/worst_ratio.json',
                   'domains/toy/challenges/worst_ratio_review_agent.md',
                   'domains/toy/challenges/worst_ratio/calibration.json',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                   'Calibration.lean',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                   'Calibration/Proof.lean', 'domains/toy/runs.json',
                   'sealed.lock', 'results/README.md',
                   'domains/toy/runs/20261202T100000Z-modeler-fake-0001/'
                   'prompt.md')
        refused = ('domains/toy/challenges/other.json',
                   'domains/toy/challenges/worst_ratio/'
                   'calibration_review_agent.md',
                   'domains/toy/challenges/worst_ratio/notes.md',
                   'domains/toy/challenges/other/calibration.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Other.lean',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Other.lean',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'results/c/result.json')
        self.assertEqual(self._refused('challenge toy@worst_ratio', *allowed),
                         [])
        self.assertEqual(
            sorted(self._refused('challenge toy@worst_ratio', *refused)),
            sorted(refused))

    def test_the_stage_of_a_calibration_attested_after_the_seal(self):
        # The material, its review, the proofs, the records of runs, the
        # lock and the index; never the challenge or its founding review.
        allowed = ('domains/toy/challenges/worst_ratio/calibration.json',
                   'domains/toy/challenges/worst_ratio/'
                   'calibration_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                   'Calibration.lean',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                   'Calibration/Proof.lean', 'domains/toy/runs.json',
                   'domains/toy/runs/20261202T100000Z-prover-fake-0001/'
                   'run.json', 'sealed.lock', 'results/README.md')
        refused = ('domains/toy/challenges/worst_ratio.json',
                   'domains/toy/challenges/worst_ratio_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean',
                   'domains/toy/challenges/worst_ratio/notes.md',
                   'domains/toy/challenges/other/calibration.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Other/Calibration.lean',
                   'domains/toy/frontier.md', 'domains/toy/questions.json',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'results/c/result.json')
        self.assertEqual(self._refused('attest toy@worst_ratio', *allowed), [])
        self.assertEqual(
            sorted(self._refused('attest toy@worst_ratio', *refused)),
            sorted(refused))
        # It shares its Lean files with no other challenge.
        self.commit({'domains/toy/challenges/worst_ratio1.json': '{}\n'},
                    'Another challenge.')
        lean = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio1/Calibration.lean'
        self.stage('attest toy@worst_ratio_1', {lean: 'x\n'})
        self.assertEqual(self._shared(), ['the challenge toy@worst_ratio1'])

    def test_the_stages_of_a_seal_and_of_the_index(self):
        self.assertEqual(
            self._refused('seal toy:one toy:two', 'sealed.lock',
                          'results/README.md', 'results/one/result.json',
                          'results/two/result.json'), [])
        self.assertEqual(
            self._refused('seal toy:one', 'results/two/result.json',
                          'results/one/review.md'),
            ['results/one/review.md', 'results/two/result.json'])
        self.assertEqual(self._refused('index', 'results/README.md'), [])
        self.assertEqual(self._refused('index', 'sealed.lock'), ['sealed.lock'])
        # The index stage of a paper also records the paper.
        self.assertEqual(
            self._refused('index', 'domains/toy/paper_runs/toy-1202-1000.json'),
            [])
        self.assertEqual(
            self._refused('index', 'domains/toy/paper_runs/a/b.json',
                          'domains/toy/runs.json'),
            ['domains/toy/paper_runs/a/b.json', 'domains/toy/runs.json'])

    def test_every_commit_counts_and_so_does_every_kind_of_change(self):
        # The first of two commits, where a pipeline commits what its agents
        # wrote; the last one is the seal.
        self.stage('setup toy', {'README.md': 'x\n'},
                   {'domains/toy/checkers.py': 'x\n'})
        self.assertEqual(len(self.problems('changes README.md')), 1)
        # A file that the base has, changed and then deleted.
        for text in ('changed\n', None):
            with self.subTest(text=text):
                self.git('reset', '-q', '--hard', self.base)
                self.stage('index', {'a.txt': text})
                self.assertEqual(len(self.problems('changes a.txt')), 1)

    def test_an_agents_stage_and_the_owners_own_have_no_shape(self):
        for line in ('research toy:claim', 'manual'):
            with self.subTest(line=line):
                self.assertEqual(
                    self._refused(line, 'README.md', 'sealed.lock'), [])
                self.stage(line, {'sealed.lock': stage_fixture.lock(toy='1')})
                self.assertEqual(self.plan().problems, ())
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_two_packs_do_not_share_a_lean_directory(self):
        lean = 'lean/LoopGT/Domains/Toy/Proofs.lean'

        def manifest(name: str, module: str = 'LoopGT.Domains.Toy') -> str:
            return json.dumps({
                **json.loads(stage_fixture.MANIFEST), 'name': name,
                'lean_module': module
            })

        # A name that the layout gives the directory of another pack.
        self.stage('setup toy_', {
            'domains/toy_/domain.json': manifest('toy_'),
            lean: 'x\n'
        })
        (found,) = self.problems('names a unit whose Lean files')
        self.assertEqual(
            found, 'the stage "setup toy_" names a unit whose Lean files are '
            'also those of the pack toy: the layout names them alike, or a '
            'manifest names the directory of another pack. Rename the unit, '
            'or merge the change as the owner\'s own, with the line '
            '"LoopGT-Stage: manual"')
        self.assertEqual(len(self.plan().problems), 1)
        self.git('reset', '-q', '--hard', 'HEAD^')
        # The stage is refused as a whole, also if it changes no Lean file.
        self.stage('setup toy_', {'domains/toy_/domain.json': manifest('toy_')})
        self.assertEqual(self._shared(), ['the pack toy'])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # A pack whose manifest names the directory of this one.
        self.commit({'domains/nfg/domain.json': manifest('nfg')},
                    'Another pack.')
        self.stage('setup toy', {lean: 'x\n'})
        self.assertEqual(self._shared(), ['the pack nfg'])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # A manifest that names another module says so, and gives no files.
        self.stage('setup nfg', {'lean/LoopGT/Domains/Nfg/Setup.lean': 'x\n'})
        (found,) = self.problems('changes lean/LoopGT/Domains/Nfg/Setup.lean')
        self.assertIn(
            'which its pipeline does not write: the manifest of nfg names '
            'the Lean module "LoopGT.Domains.Toy", not LoopGT.Domains.Nfg',
            found)
        self.assertEqual(self._shared(), [])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # A pack whose manifest cannot be read has the directory of its name.
        self.commit({'domains/a_b/domain.json': 'not JSON'}, 'A broken pack.')
        self.stage(
            'setup a__b', {
                'domains/a__b/domain.json':
                    manifest('a__b', 'LoopGT.Domains.AB'),
                'lean/LoopGT/Domains/AB/Setup.lean':
                    'x\n'
            })
        self.assertEqual(self._shared(), ['the pack a_b'])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # A pack that the stage itself adds beside its own.
        self.stage(
            'setup one1', {
                'domains/one1/domain.json':
                    manifest('one1', 'LoopGT.Domains.One1'),
                'domains/one_1/domain.json':
                    'not JSON'
            })
        self.assertEqual(self._shared(), ['the pack one_1'])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # The challenge of a pack is in the pack's directory.
        self.stage('challenge toy@q', {'domains/toy/challenges/q.json': '{}\n'})
        self.assertEqual(self._shared(), ['the pack nfg'])
        self.git('reset', '-q', '--hard', 'HEAD^')
        # A module inside the directory, or around it, has files there too.
        for module in ('LoopGT.Domains.Toy.Sub', 'LoopGT.Domains', 'LoopGT'):
            with self.subTest(module=module):
                self.commit(
                    {'domains/nfg/domain.json': manifest('nfg', module)},
                    'Another module.')
                self.stage('setup toy', {lean: 'x\n'})
                self.assertEqual(self._shared(), ['the pack nfg'])
                self.git('reset', '-q', '--hard', 'HEAD^')
        self.commit(
            {'domains/nfg/domain.json': manifest('nfg', 'LoopGT.Domains.Toys')},
            'A module beside it.')
        self.stage('setup toy', {lean: 'x\n'})
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', 'HEAD^')

    def test_two_challenges_do_not_share_a_lean_file(self):
        lean = 'lean/LoopGT/Domains/Toy/Challenges/X1.lean'
        self.commit({'domains/toy/challenges/x1.json': '{}\n'}, 'A challenge.')
        self.assertEqual(self._refused('challenge toy@x1', lean), [])
        self.stage('challenge toy@x1', {lean: 'x\n'})
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', 'HEAD^')
        for files in ({
                'domains/toy/challenges/x_1.json': '{}\n',
                lean: 'x\n'
        }, {
                'domains/toy/challenges/x_1.json': '{}\n'
        }):
            with self.subTest(files=sorted(files)):
                self.stage('challenge toy@x_1', files)
                self.assertEqual(self._shared(), ['the challenge toy@x1'])
                self.assertEqual(len(self.plan().problems), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')
        # Another challenge of the pack, under another name, shares nothing.
        self.commit({'domains/toy/challenges/other.json': '{}\n'},
                    'Another challenge.')
        self.stage('challenge toy@worst_ratio',
                   {'domains/toy/challenges/worst_ratio.json': '{}\n'})
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', 'HEAD^')
        # The review of a challenge is no challenge.
        self.commit({'domains/toy/challenges/x_1_review_agent.md': 'x\n'},
                    'A review.')
        self.stage('challenge toy@x1', {lean: 'x\n'})
        self.assertEqual(self.plan().problems, ())

    def test_a_manifest_without_a_module_gives_no_lean_directory(self):
        for manifest in ('{}', '[]', '5'):
            with self.subTest(manifest=manifest):
                self.stage(
                    'setup toy', {
                        'domains/toy/domain.json': manifest,
                        'lean/LoopGT/Domains/Toy/Setup.lean': 'x\n'
                    })
                self.assertEqual(
                    len(self.problems('changes lean/LoopGT/Domains')), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_the_paths_are_those_of_the_records_modules(self):
        # Repeated in ci/gate/stages.py so that it imports only ci and the
        # frozen core.
        self.assertEqual(stages.TRAILER, paper_record.TRAILER)
        self.assertEqual(stages.INDEX_PATH, ledger.INDEX_PATH)
        self.assertEqual(stages.RECORD_NAME, ledger.RECORD_NAME)
        self.assertEqual(stages.RUNS_NAME, unit_runs.FILE_NAME)
        self.assertEqual(stages.RUN_FILES_NAME, run_files.DIR_NAME)
        self.assertEqual(stages.PAPER_RUNS_NAME, paper_runs.DIR_NAME)
        self.assertEqual(f'domains/toy/{stages.FRONTIER_NAME}',
                         frontier.path('toy'))
        self.assertEqual(f'domains/toy/{stages.REGISTER_NAME}',
                         questions.path('toy'))
        self.assertEqual(stages.PROPOSALS, frontier.PROPOSALS)

    def test_the_kinds_of_stage_that_the_pipelines_write(self):
        # auto-paper writes these lines (loopgt.pipelines.paper), which the
        # gate reads.
        for line, kind in (('setup toy', stages.SETUP),
                           ('calibrate toy', stages.CALIBRATE), ('survey toy',
                                                                 stages.SURVEY),
                           ('challenge toy@worst_ratio', stages.CHALLENGE),
                           ('attest toy@worst_ratio',
                            stages.ATTEST), ('solve toy:a_claim', stages.SOLVE),
                           ('research toy:a_claim',
                            stages.RESEARCH), ('seal toy:a_claim', stages.SEAL),
                           (paper_record.INDEX_LINE, stages.INDEX)):
            with self.subTest(line=line):
                stage, problem = stages.read_stage(
                    f'Merge.\n\n{paper_record.TRAILER}: {line}\n')
                self.assertEqual((stage.kind, problem), (kind, ''))
        self.assertEqual(stages.ATTEST, 'attest')
        self.assertIn(stages.ATTEST, stages.PIPELINE_KINDS)
        self.assertEqual(set(stages.KINDS),
                         {*stages.AGENT_KINDS, *stages.PIPELINE_KINDS})

    def test_the_checks_of_protected_files_import_only_the_frozen_core(self):
        done = subprocess.run([
            sys.executable, '-c', 'import sys\n'
            'from ci.gate import protected, commit_messages, lean_lint\n'
            'print("\\n".join(sorted(name for name in sys.modules '
            'if name.split(".")[0] == "loopgt")))'
        ],
                              cwd=_ROOT,
                              capture_output=True,
                              text=True,
                              check=True)
        loaded = done.stdout.split()
        self.assertIn('loopgt.core.freeze', loaded)
        # The package itself runs too, and is a protected path for that.
        self.assertEqual(
            [name for name in loaded if not name.startswith('loopgt.core')],
            ['loopgt'])
        self.assertTrue(protected.is_protected('loopgt/__init__.py', [], set()))
        self.assertTrue(
            protected.is_protected('loopgt/core/__init__.py', ['loopgt/core/'],
                                   set()))


class QuestionsTest(_ShapeTestCase):
    """A challenge's stage that registers its question adds it, and no more."""

    def test_a_challenge_writes_the_open_questions_only_to_register_one(self):
        open_questions = (_FRONTIER, _REGISTER)
        text, register = _listed('big')
        files = {_FRONTIER: text, _REGISTER: register}
        # No reduction assumes the question, so its pipeline registers none.
        self.stage('challenge toy@big', files)
        self.assertEqual(
            len(self.problems('which its pipeline does not write')), 2)
        self.git('reset', '-q', '--hard', self.base)
        # The hypothesis of a reduction, which no register has yet.
        reduction = self.commit(_reduction('big'), 'A reduction.')
        self.stage('challenge toy@big', files)
        self.assertEqual(self.plan().problems, ())
        # Another question than the one that the reduction assumes.
        self.git('reset', '-q', '--hard', reduction)
        self.assertEqual(
            sorted(self._refused('challenge toy@other', *open_questions)),
            sorted(open_questions))
        # A register that has the question, or that cannot be read.
        for before in (json.dumps({'big': {}}), 'not JSON', '[]',
                       json.dumps({'another': 5})):
            with self.subTest(register=before):
                self.git('reset', '-q', '--hard', reduction)
                self.commit({_REGISTER: before}, 'Register.')
                self.stage('challenge toy@big', files)
                self.assertEqual(
                    len(self.problems('which its pipeline does not write')), 2)
        # An empty file is an empty register, as for the records module,
        # and white space is no register.
        self.git('reset', '-q', '--hard', reduction)
        self.commit({_REGISTER: ''}, 'An empty register.')
        self.assertEqual(questions.parse(''), {})
        self.stage('challenge toy@big', files)
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', reduction)
        self.commit({_REGISTER: '\n'}, 'No register.')
        with self.assertRaises(questions.QuestionsError):
            questions.parse('\n')
        self.stage('challenge toy@big', files)
        self.assertEqual(
            len(self.problems('which its pipeline does not write')), 2)

    def test_a_stage_that_registers_its_question_does_only_that(self):
        self.commit(_reduction('big'), 'A reduction.')
        text, register = _listed('worst_ratio')
        self.commit({_FRONTIER: text, _REGISTER: register}, 'A survey.')
        after, registered = _listed('worst_ratio', 'big')
        records = json.loads(registered)
        self.stage('challenge toy@big', {
            _FRONTIER: after,
            _REGISTER: registered
        })
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', 'HEAD^')
        # ``questions.update`` takes every title from the list.
        retitled = {
            **records, 'worst_ratio': {
                **records['worst_ratio'], 'title': 'Another title'
            }
        }
        self.stage('challenge toy@big', {
            _FRONTIER: after,
            _REGISTER: questions.dump(retitled)
        })
        self.assertEqual(self.plan().problems, ())
        self.git('reset', '-q', '--hard', 'HEAD^')
        for name, changed in (
            ('a changed record', {
                **records, 'worst_ratio': {
                    **records['worst_ratio'], 'status': 'withdrawn',
                    'reason': 'None.'
                }
            }),
            ('a removed record', {
                'big': records['big']
            }),
            ('a second record', {
                **records, 'more': {
                    **records['big'], 'number': 3
                }
            }),
        ):
            with self.subTest(register=name):
                self.stage('challenge toy@big', {
                    _FRONTIER: after,
                    _REGISTER: questions.dump(changed)
                })
                self.assertEqual(
                    len(self.problems('adds the record of that question')), 1)
                self.assertEqual(len(self.plan().problems), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')
        inside = after.replace('*   **Upper bound.**',
                               '*   **Lower bound.** 5.\n*   **Upper bound.**',
                               1)
        self.assertEqual(len(inside.split('\n')), len(after.split('\n')) + 1)
        for name, changed in (
                # The parts of the two sections have one text, so this is
                # also the list with lines put in, though not a section.
            ('a changed line', after.replace('Some text.', 'A better bound.',
                                             1)),
            ('a line put into another section', inside),
            ('a removed section', _listed('big')[0]),
            ('two places', 'One more line.\n' + after),
            ('two sections',
             after.replace(f'## {frontier.PROPOSALS}',
                           f'## More\n\nText.\n\n## {frontier.PROPOSALS}')),
        ):
            with self.subTest(frontier=name):
                self.stage('challenge toy@big', {
                    _FRONTIER: changed,
                    _REGISTER: registered
                })
                self.assertEqual(
                    len(self.problems('puts one section into the list')), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_list_gets_one_section_as_the_pipeline_writes_it(self):
        parts = {**_PARTS, 'Id': '`big`'}
        title = 'Open questions on `toy`'
        one = frontier.with_question('', 'One', {
            **_PARTS, 'Id': '`one`'
        }, title)
        without = one.split(f'## {frontier.PROPOSALS}')[0]
        self.assertNotIn(frontier.PROPOSALS, without)
        # No file, a file without the last section, and a file with it.
        for before in ('', without, without.rstrip('\n'), one):
            with self.subTest(before=before[-30:]):
                after = frontier.with_question(before, 'Big', parts, title)
                self.assertTrue(_adds_section(before, after))
        # The pipeline reads and writes the list as text: the line ends and
        # the white space at the end of a line are not kept.
        for before in (one.replace('\n',
                                   '\r\n'), without.rstrip('\n') + '  \n'):
            with self.subTest(before=before[-12:]):
                after = frontier.with_question(before.replace('\r\n', '\n'),
                                               'Big', parts, title)
                self.assertTrue(_adds_section(before, after))
        # A new list with two questions is more than one section.
        two = frontier.with_question(one, 'Big', parts, title)
        self.assertFalse(_adds_section('', two))
        # A heading has a title, as the records module reads it.
        untitled = two.replace('## Big', '## ')
        self.assertEqual([title for title, _ in frontier.ids(untitled)],
                         ['One'])
        self.assertFalse(_adds_section(one, untitled))
        # A part of several lines is indented, so it is no heading.
        long = frontier.with_question(one, 'Big', {
            **parts, 'Question': 'A first line.\n## Not a heading.'
        }, title)
        self.assertTrue(_adds_section(one, long))

    def test_what_is_one_more_section(self):
        # A section put into the middle of another, a line put at the end
        # of one, and one of two equal lines removed.
        for before, after in (
            ('# T\n\n## A\n\none\ntwo\n',
             '# T\n\n## A\n\none\n## B\n\nx\ntwo\n'),
            ('# T\n\n## A\n\none\n', '# T\n\n## A\n\none\ntwo\n'),
            ('# T\n\n## A\n\none\n\n## B\n\nx\n',
             '# T\n\n## A\n\none\ntwo\n\n## B\n\nx\n'),
            ('# T\n\n## A\n\nx\nx\n', '# T\n\n## A\n\nx\n'),
        ):
            with self.subTest(after=after):
                self.assertFalse(_adds_section(before, after))
        # A section at the end after a blank line, which is what
        # ``frontier.with_question`` writes into a list without proposals,
        # and a list that did not change.
        self.assertTrue(
            _adds_section('# T\n\n## A\n\nx\n',
                          '# T\n\n## A\n\nx\n\n## B\n\ny\n'))
        self.assertTrue(
            _adds_section('# T\n\n## A\n\nx\n', '# T\n\n## A\n\nx\n\n'))

    def test_a_stage_that_may_register_and_leaves_the_list_alone(self):
        self.commit(_reduction('big'), 'A reduction.')
        text, register = _listed('worst_ratio')
        self.commit({_FRONTIER: text, _REGISTER: register}, 'A survey.')
        self.stage('challenge toy@big',
                   {'domains/toy/challenges/big.json': '{}\n'})
        self.assertEqual(self.plan().problems, ())

    def test_a_register_that_cannot_be_read_after_the_stage(self):
        self.commit(_reduction('big'), 'A reduction.')
        text, register = _listed('worst_ratio')
        self.commit({_FRONTIER: text, _REGISTER: register}, 'A survey.')
        after, _ = _listed('worst_ratio', 'big')
        self.stage('challenge toy@big', {
            _FRONTIER: after,
            _REGISTER: 'not JSON\n'
        })
        self.assertEqual(len(self.problems('adds the record of that question')),
                         1)
        self.assertEqual(len(self.plan().problems), 1)


class SealTest(stage_fixture.BranchTestCase):
    """A pipeline's stage adds the seals of its units and changes none."""

    def test_a_stage_seals_the_units_it_names(self):
        self.commit({'sealed.lock': stage_fixture.lock(toy='1')},
                    'A sealed Setup.')
        for line, lock, words in (
            ('seal toy:one', stage_fixture.lock(toy='1', toy__one='2'), ''),
            ('seal toy:one toy:two',
             stage_fixture.lock(toy='1', toy__one='2', toy__two='3'), ''),
            ('challenge toy@q', stage_fixture.lock(toy='1', toy_at_q='2'), ''),
            ('setup other', stage_fixture.lock(toy='1', other='2'), ''),
                # An unsealed draft of a challenge seals nothing.
            ('challenge toy@q', stage_fixture.lock(toy='1'), ''),
            ('seal toy:one', stage_fixture.lock(toy='1', toy__two='2'),
             'the stage "seal toy:one" seals toy:two: a stage seals exactly '
             'the units that its line names'),
            ('seal toy:one',
             stage_fixture.lock(toy='1', toy__one='2', toy__two='3'),
             'seals toy:one, toy:two: a stage seals exactly'),
            ('seal toy:one', stage_fixture.lock(toy='1'), 'seals no unit'),
            ('challenge toy@q', stage_fixture.lock(toy='1', toy__claim='2'),
             'the stage "challenge toy@q" seals toy:claim: a stage seals no '
             'unit but the one that its line names'),
            ('setup other', stage_fixture.lock(toy='1', other='2',
                                               toy_at_q='3'),
             'seals other, toy@q: a stage seals no unit but the one'),
        ):
            with self.subTest(line=line, lock=lock):
                self.stage(line, {'sealed.lock': lock})
                found = self.problems(' seals ')
                self.assertEqual(len(found), 1 if words else 0, found)
                if words:
                    self.assertIn(words, found[0])
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_stage_that_names_no_unit_seals_none(self):
        self.stage(
            'index', {
                'results/README.md': 'x\n',
                'sealed.lock': stage_fixture.lock(toy__one='1')
            })
        (found,) = self.problems(' seals ')
        self.assertEqual(
            found, 'the stage "index" seals toy:one: a stage seals no unit, '
            'since its line names none')

    def test_a_stage_of_seals_holds_claims_or_solutions_not_both(self):
        self.commit(
            {
                'domains/toy/claims/one.json': '{"theorem": "T.one"}\n',
                'domains/toy/claims/two.json': '{"theorem": "T.two"}\n',
                'domains/toy/claims/solved.json': '{"challenge": "q"}\n',
                'domains/toy/claims/also.json': '{"challenge": "q"}\n',
            }, 'Two claims and two solutions.')
        for line, mixed in (('toy:one toy:two',
                             ''), ('toy:solved toy:also',
                                   ''), ('toy:one toy:solved', 'toy:solved'),
                            ('toy:also toy:one toy:solved',
                             'toy:also, toy:solved')):
            with self.subTest(line=line):
                self.stage(
                    f'seal {line}', {
                        'sealed.lock':
                            stage_fixture.lock(
                                **{
                                    unit.replace(':', '__'): '1'
                                    for unit in line.split()
                                })
                    })
                found = self.problems('names solutions')
                self.assertEqual(len(found), 1 if mixed else 0, found)
                if mixed:
                    self.assertIn(
                        f'names solutions ({mixed}) and other claims: what '
                        'seal-claim sealed and what seal-solutions sealed are '
                        'two stages', found[0])
                self.assertEqual(len(self.plan().problems), len(found))
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_stage_changes_and_removes_no_seal(self):
        self.commit({'sealed.lock': stage_fixture.lock(toy='1', toy__old='1')},
                    'Two sealed units.')
        for lock, names in ((stage_fixture.lock(toy='changed',
                                                toy__old='1',
                                                toy__one='2'), ['toy']),
                            (stage_fixture.lock(toy__one='2'),
                             ['toy', 'toy:old'])):
            with self.subTest(lock=lock):
                self.stage('seal toy:one', {'sealed.lock': lock})
                self.assertEqual([
                    problem.split('the seal of ')[1].split(':')[0] +
                    (':old' if 'toy:old' in problem else '')
                    for problem in self.problems('changes or removes the seal')
                ], names)
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_lock_that_cannot_be_read_seals_nothing(self):
        # Read as the core reads it: never as an empty lock.
        self.commit({'sealed.lock': stage_fixture.lock(toy='1')},
                    'A sealed Setup.')
        for lock in ('{"units": []}\n', 'not JSON\n', '[]\n', '5\n',
                     '{"units": {"toy": {"files": {"x": "1"}}}}\n'):
            with self.subTest(lock=lock):
                self.stage('seal toy:one', {'sealed.lock': lock})
                plan = self.plan()
                self.assert_problem(
                    plan, 'the stage "seal toy:one": sealed.lock is unreadable')
                self.assertEqual(self.problems(' seals '), [])
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_the_seals_and_the_register_are_those_before_the_stage(self):
        # Not those before its last commit: an earlier commit of the stage
        # cannot remove what the last one then replaces.
        start = self.commit(
            {
                'sealed.lock': stage_fixture.lock(toy='1', toy__old='1'),
                _REGISTER: json.dumps({'big': {}}),
                **_reduction('big')
            }, 'Two sealed units and a question.')
        self.stage('seal toy:one', {'sealed.lock': stage_fixture.lock(toy='1')},
                   {'sealed.lock': stage_fixture.lock(toy='1', toy__one='2')})
        self.assert_problem(self.plan(),
                            'changes or removes the seal of toy:old')
        self.git('reset', '-q', '--hard', start)
        self.stage('challenge toy@big', {_REGISTER: '{}\n'}, {_FRONTIER: 'x\n'})
        self.assertEqual(
            len(self.problems('which its pipeline does not write')), 2)

    def test_a_link_whose_target_reads_as_a_lock_seals_nothing(self):
        # Git stores the target of a link as its text, and here that text
        # is a lock with one more seal: it is no lock, whatever it reads.
        self.commit({'sealed.lock': stage_fixture.lock(toy='1')},
                    'A sealed Setup.')
        self.git('switch', '-q', '-c', 'side')
        (self.root / 'sealed.lock').unlink()
        os.symlink(
            stage_fixture.lock(toy='1', toy__one='2').strip(),
            self.root / 'sealed.lock')
        self.commit({}, 'A link whose target is the text of a lock.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: seal toy:one')
        plan = self.plan()
        self.assert_problem(plan, 'sealed.lock is not a regular file')
        self.assertEqual(self.problems(' seals '), [])

    def test_a_link_at_the_lock_hides_no_seal(self):
        # Git stores the target of a link, which is no lock: the stage's
        # seals cannot be read, and the check of protected files refuses
        # the link.
        self.commit({'sealed.lock': stage_fixture.lock(toy='1')},
                    'A sealed Setup.')
        self.git('switch', '-q', '-c', 'side')
        self.git('mv', 'sealed.lock', 'domains/toy/seals.json')
        (self.root / 'sealed.lock').symlink_to('domains/toy/seals.json')
        self.commit({}, 'Move the lock.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: seal toy:one')
        plan = self.plan()
        self.assert_problem(plan, 'sealed.lock is not a regular file')
        segment = plan.segments[-1]
        self.assertEqual(protected.lock_problems(self.root, segment.head),
                         ['sealed.lock (git mode 120000)'])
        self.assertEqual(protected.links(self.root, segment.base, segment.head),
                         ['sealed.lock'])


if __name__ == '__main__':
    unittest.main()
