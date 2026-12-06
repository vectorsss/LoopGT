"""A small repository with a model, results and their history, for the site."""

import hashlib
import json
import pathlib
import shutil
import tempfile
from typing import Any

from loopgt.records import sources
from loopgt.records import unit_runs
from loopgt.website import corpus
from loopgt.website import layout
from tests import fake_repo
from tests import git_fixture
from tests.records import unit_runs_test

_LEAN = 'lean/LoopGT/Domains/Toy'
SETUP_FILES = ('domains/toy/domain.json', f'{_LEAN}/Setup.lean',
               f'{_LEAN}/Statements.lean')
SEALED_AT = '2026-11-22T13:21:19+00:00'
RESEARCH_RUN = '20261121T100000Z-researcher-codex-a06c'
REVIEW_RUN = '20261121T110000Z-reviewer-claude-code-45ed'

CALIBRATION = '''\
# Calibration of `toy`

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that a game exists.

## `firstBound` (calibration)

`Stmt_firstBound` is Theorem 1: `a < b` for **every** game.

*   **Proof idea.** None.
'''
FINDINGS = '''\
Written by agents, not reviewed by a human.

# Findings about the source of `toy`

## Unstated assumptions

### The sign of `a`

*   **Where.** Section 2.

### The sign of `b`

*   **Where.** Section 3.

## Typographic inconsistencies

### An index

*   **Where.** Section 4.
'''
FRONTIER = '''\
Written by agents, not reviewed.

# Open questions on `toy`

A toy game. [The source](https://example.org/source)

## Tree games

*   **Id.** `toy_tree_games`
*   **Question.** What is the ratio of a tree? [P, Section 6](https://example.org/p)
*   **Lower bound.** `13/9`.
*   **Upper bound.** `17/7`.
*   **Our claims.** `better_bound` moves it.
    [Result](../../results/better_bound/result.json)
*   **Beyond the Setup.** Nothing.

## Star games

*   **Id.** `toy_star_games`
*   **Question.** What is the ratio of a star?
*   **Lower bound.** none known
*   **Upper bound.** none known
*   **Our claims.** None.
*   **Beyond the Setup.** Nothing.

## Proposals

*   none
'''
# The register of FRONTIER, with a question that left the list.
REGISTER = {
    'toy_tree_games': {
        'number': 1,
        'title': 'Tree games',
        'listed': '2026-11-24',
        'status': 'open'
    },
    'toy_star_games': {
        'number': 2,
        'title': 'Star games',
        'listed': '2026-11-24',
        'status': 'open'
    },
    'toy_old_games': {
        'number': 3,
        'title': 'Old games',
        'listed': '2026-11-23',
        'status': 'superseded',
        'superseded_by': ['toy_tree_games']
    },
}
METHOD = '# Method\n\nHow it *works*. [More](trust_levels.md)\n'
JOIN = '# Instructions for agents\n\nRead the index first.\n'


def claim_files(result_id: str) -> tuple[str, str]:
    """Returns the files of a claim unit."""
    camel = ''.join(part.capitalize() for part in result_id.split('_'))
    return (f'domains/toy/claims/{result_id}.json',
            f'{_LEAN}/Claims/{camel}.lean')


def _digests(files: dict[str, str], names: tuple[str, ...]) -> dict[str, str]:
    """The sha256 digests of some of the files, as ``sealed.lock`` records
    them."""
    return {
        name: hashlib.sha256(files[name].encode('utf-8')).hexdigest()
        for name in names
    }


def lock(*result_ids: str) -> str:
    """Returns a sealed.lock with the model and some claims, with the
    digests of their files and no imports or records."""
    units: dict[str, Any] = {
        'toy': {
            'kind': 'setup',
            'sealed_at': SEALED_AT,
            'files': _digests(_setup_files(), SETUP_FILES),
            'imports': {},
        }
    }
    for number, result_id in enumerate(result_ids):
        units[f'toy:{result_id}'] = {
            'kind': 'claim',
            'sealed_at': f'2026-11-2{number + 3}T10:00:00+00:00',
            'files': _digests(claim(result_id), claim_files(result_id)),
            'imports': {},
            'review': {
                'file': f'results/{result_id}/review.md',
                'run_id': REVIEW_RUN,
                'backend': 'claude-code',
                'model': 'some-model',
            },
        }
    return json.dumps({'attestations': {}, 'schema': 2, 'units': units})


def record(result_id: str, **fields) -> str:
    """Returns a result.json."""
    return json.dumps({
        'id': result_id,
        'domain': 'toy',
        'result_class': 'bound',
        'claim': f'The claim {result_id} says n*pi/(a*b) < 1.',
        'trust_level': 'L1',
        'status': 'candidate',
        'lean_theorem': f'LoopGT.Toy.{result_id}',
        **fields
    })


def use(role: str, place: str, value: str | None = None, **more) -> dict:
    """Returns a use of a source record."""
    return {'role': role, 'place': place, 'value': value, **more}


def source(title: str, *uses: dict, **fields) -> dict:
    """Returns a source record of a result."""
    note = {} if uses else {'note': f'Why {title} is cited.'}
    return fake_repo.source(title=title, uses=list(uses), **note, **fields)


MODEL_SOURCE = {
    'authors': ['A. Alpha', 'B. Beta'],
    'full_names': ['Ada Alpha', None],
    'doi': '10.1000/model',
    'year': 2005,
}
PREPRINT = {
    'authors': ['C. Gamma'],
    'venue': 'Some preprint server',
    'year': 2023,
    'links': ['https://example.org/preprint.pdf'],
}
PUBLISHED = {
    'authors': ['Carl Gamma'],
    'venue': 'Journal of Trees 1',
    'doi': '10.1000/trees',
    'year': 2026,
    'read': 'none',
    'links': ['https://doi.org/10.1000/trees'],
}


def better_bound_sources() -> list[dict]:
    """Returns the source records of the result ``better_bound``."""
    return [
        source('The toy game', use('model', 'Section 2'),
               use('construction', 'Theorem 2'),
               use('upper_bound', 'Theorem 1', '5/2'), **MODEL_SOURCE),
        source('The ratio of trees',
               use('lower_bound', 'Theorem 1.1', '13/9', improved_to='> 59/40'),
               use('poses_question', 'Section 6', answered='part'), **PREPRINT),
        source('The ratio of trees', **PUBLISHED),
        source('A question',
               use('poses_question', 'Section 7', answered='full'),
               use('poses_question', 'Section 8'),
               authors=['D. Delta']),
        source('An older result',
               use('contains_result', 'Example 5.4'),
               authors=['É. Épsilon'],
               read='abstract'),
    ]


def sources_json(*records: dict) -> str:
    """Returns a sources.json."""
    return sources.render(records)


def _setup_files() -> dict[str, str]:
    """Returns the files of the model's Setup."""
    targets = [('familyNonempty', 'nonempty'), ('firstBound', 'calibration'),
               ('secondBound', 'calibration')]
    return {
        'domains/toy/domain.json':
            json.dumps({
                'name':
                    'toy',
                'title':
                    'Alpha-Beta (2005): a toy game',
                'lean_module':
                    'LoopGT.Domains.Toy',
                'result_classes': ['bound'],
                'targets': [{
                    'theorem': f'LoopGT.Toy.{name}',
                    'statement': f'LoopGT.Toy.Stmt_{name}',
                    'kind': kind,
                } for name, kind in targets],
            }),
        f'{_LEAN}/Setup.lean':
            'def setup := 1\n',
        f'{_LEAN}/Statements.lean':
            'def Stmt_x : Prop := True\n',
    }


def model_files() -> dict[str, str]:
    """Returns the files of the model."""
    model = fake_repo.source(title='The toy game', **MODEL_SOURCE)
    del model['uses']
    return {
        'FROZEN': '',
        **_setup_files(),
        'domains/toy/calibration.md': CALIBRATION,
        'domains/toy/findings.md': FINDINGS,
        'domains/toy/frontier.md': FRONTIER,
        'domains/toy/questions.json': json.dumps(REGISTER),
        'domains/toy/sources.json': sources_json(model),
        'docs/method.md': METHOD,
        'agents/prompts/join.md': JOIN,
        f'{_LEAN}/Proofs.lean': 'theorem known_bound : True := trivial\n',
        'sealed.lock': lock(),
    }


def claim(result_id: str, **fields) -> dict[str, str]:
    """Returns the files of a claim and its result, without a review."""
    manifest, lean = claim_files(result_id)
    return {
        manifest:
            json.dumps({
                'theorem': f'LoopGT.Toy.{result_id}',
                'statement': f'LoopGT.Toy.Stmt_{result_id}',
            }),
        lean:
            f'/-- Text. -/\ndef Stmt_{result_id} : Prop :=\n'
            '  ∀ n, 0 < n →\n    n < n + 1\n\nend\n',
        f'results/{result_id}/claim.md':
            'The claim.\n',
        f'results/{result_id}/result.json':
            record(result_id, **fields),
        f'results/{result_id}/summary.md':
            '# A summary\n\nIt *holds*.\n',
    }


def review(verdict: str, grade: str | None = None) -> str:
    """Returns a review."""
    changes = ('## Required changes\n\n'
               '1.  [wording] Cite it. Done when: cited.\n')
    end = f'SIGNIFICANCE: {grade}\n' if grade else ''
    return f'# Review\n\n{changes}\n{end}VERDICT: {verdict}\n'


class SiteTestCase(git_fixture.GitTestCase):
    """A repository with a model and four results, the same for every test.

    It is made for the first test of a class, and the others get a copy.
    """
    _made: pathlib.Path

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp_dir.cleanup)
        cls._made = pathlib.Path(temp_dir.name) / 'repository'

    def setUp(self):
        super().setUp()
        if self._made.exists():
            shutil.rmtree(self.root / '.git')
            shutil.copytree(self._made, self.root, dirs_exist_ok=True)
            return
        self.commit(model_files())
        self.add_better_bound()
        self.add_others()
        shutil.copytree(self.root, self._made)

    def add_better_bound(self) -> None:
        """Adds a sealed result graded incremental, after two rounds."""
        result = 'results/better_bound'
        self.commit({
            **claim('better_bound', research_run=RESEARCH_RUN),
            f'{result}/sources.json':
                sources_json(*better_bound_sources()),
        })
        self.commit({f'{result}/review.md': review('REVISE', 'KNOWN')})
        self.commit({f'{result}/claim.md': 'The revised claim.\n'})
        graded = {
            'title': 'Trees: a better bound',
            'research_run': RESEARCH_RUN,
            'review_run': REVIEW_RUN,
            'review_verdict': 'APPROVE',
            'review_significance': 'INCREMENTAL',
            'unverified_sources': ['É. Épsilon, An older result'],
        }
        self.commit({
            f'{result}/review.md':
                review('APPROVE', 'INCREMENTAL'),
            f'{result}/result.json':
                record('better_bound', **graded),
            f'{result}/summary.md':
                '# A summary\n\nIt *holds*.\n\n## Review record\n\n*   Review '
                f'run: `{REVIEW_RUN}` (backend `claude-code`, model `m-1`).\n',
            # The history takes the Reviewer's model from here, not from the
            # summary.
            f'{result}/runs.json':
                unit_runs.dump([
                    unit_runs_test.entry(RESEARCH_RUN),
                    unit_runs_test.entry(REVIEW_RUN, round=2, model='m-1')
                ]),
            f'{result}/runs/{REVIEW_RUN}/prompt.md':
                'Review results/better_bound.\n',
            f'{result}/runs/{REVIEW_RUN}/output.txt':
                'Approved.\n',
        })
        self.commit({
            f'{result}/result.json':
                record('better_bound', status='verified', **graded),
            'sealed.lock':
                lock('better_bound'),
        })

    def add_others(self) -> None:
        """Adds a known result, one without a grade and a rejected one."""
        model = source('The toy game', use('model', 'Section 2'),
                       **MODEL_SOURCE)
        for result_id, fields in (('known_bound', {
                'review_verdict': 'APPROVE',
                'review_significance': 'KNOWN',
                'status': 'verified',
        }), ('new_claim', {}), ('bad_claim', {
                'review_verdict': 'REJECT',
                'review_significance': 'INCREMENTAL',
                'status': 'rejected',
        })):
            self.commit({
                **claim(result_id, **fields),
                f'results/{result_id}/sources.json':
                    sources_json(model),
            })
        self.commit({'sealed.lock': lock('better_bound', 'known_bound')})

    def corpus(self) -> corpus.Corpus:
        """Returns what the site of the repository shows."""
        return corpus.load(self.root)

    def page(self) -> layout.Page:
        """Returns a page of the site of the repository."""
        return layout.Page(self.corpus(), layout.PAPERS)
