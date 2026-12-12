"""A write-up: a paper about results that the ledger holds, as a task of
the executor.

The last step of the loop: what agents proposed, machines verified and the
ledger holds is written up as a paper (``loopgt.records.writeups``). Three
runs make it, and code holds each to what the records say:

*   The **Comparator**, a Writer's run, picks from the results of a domain
    that a paper may cover (``writeups.candidates``) a set that makes one
    paper, gives the paper its title and says why
    (``agents/prompts/writeup_compare.md``). Code refuses a result outside
    that list. The operator may name the results and the title instead.
*   The **Formal writer**, a Writer's run, writes the source in LaTeX
    (``agents/prompts/writer.md``): the abstract and the text of an article
    for peer review. The frame of the paper, with its title, its author
    and the footnote that says how it was made, the bibliography, and the
    README, with the Lean theorem and the levels of each result, are
    generated (``writeups``). The check of the source's form
    (``writeups.tex_problems``) and a build stand between a draft and the
    verifier.
*   The **Paper verifier**, a Reviewer's run, reads each theorem of the
    source against its Lean statement, its own reading of the Lean first,
    each citation against its record, and the whole as a referee of a
    journal would (``agents/prompts/writeup_verify.md``). It accepts the
    draft or asks for a revision, with notes that the next draft gets.

The menu
========

*   ``compare``, while the paper has no results.
*   ``write``, while there is no draft, the last draft has problems of
    form or does not build, or the verifier asked for a revision of it;
    ``drafts`` drafts at most.
*   ``verify``, when the last draft passes the form check and builds, and
    no verifier has read it.
*   ``deliver``, when the verifier accepted the last draft: the PDF is
    built from that source, the README is written with its hash, and the
    paper's folder is committed, once, and delivered as far as ``deliver``
    says. A paper that is delivered is on the menu again when the command
    asks for more: a push, or a pull request.
*   ``stop``.

A person who read the paper may have it written again: what they ask for
(``WriteupOptions.notes``) stands as a review of the last draft that asks
for a revision, whatever the verifier said, and every later run of the
task is told it. The menu is then that of a draft that was not accepted,
with ``drafts`` further drafts.

A new version of a published paper
==================================

With ``update`` the command writes the new version of a paper that is
published, from what ``main`` holds (``writeup_update``).

The default policy takes them in that order. The order is fixed by what
each needs, so no Orchestrator is asked. A run that does not start or
fails, or whose file does not pass its check, ends the invocation: the
command is run again to go on.

Where the work is
=================

Each run works in a fresh work tree, which goes when it ends; the
operator's work tree is not touched. The drafts are commits on the paper's
branch, ``writeup/<name>``, which starts at the commit that the command
was first run on: the verifier reads the source of a commit, as any run
reads a work tree. Of what a writer's run left in its tree, only the
plain ``.tex`` files of the paper's ``latex/`` are read, as text; the
draft is committed in another fresh tree, with what code writes beside
them, so nothing else that the run left reaches a commit. An agent commits
no PDF: the build and the commit that adds ``paper.pdf`` are this
pipeline's, run by the operator.

What a paper says is public text, so its pull request is a person's to
read and to merge (``ci/gate/classes.py``): the verifier is an agent, and
the README says so. The record of the task is ``runs/writeup/<name>.json``,
which is not committed; started again, the task goes on after its last
step.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import hashlib
import json
import os
import pathlib
from typing import Any

from loopgt.core import paths
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import actions
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import executor as executor_lib
from loopgt.pipelines import inbox
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import writeup_build
from loopgt.pipelines import writeup_tasks
from loopgt.pipelines import writeup_update
from loopgt.records import unit_runs
from loopgt.records import writeups

STATE_DIR = 'writeup'
BRANCH_PREFIX = 'writeup/'
WRITER = 'writer'
VERIFIER = 'reviewer'
OPERATOR = writeup_tasks.OPERATOR
DRAFTS = 3

COMPARE = actions.Action(
    'compare', actions.RUN,
    'One run picks, from the results of the domain that a paper may cover, '
    'a set that makes one paper, and gives the paper its title.')
WRITE = actions.Action(
    'write', actions.RUN,
    'One run writes the source of the paper in LaTeX, or revises the last '
    'draft. Code checks its form and builds it.')
VERIFY = actions.Action(
    'verify', actions.RUN,
    'One run reads each theorem of the last draft against its Lean '
    'statement, each citation against its record and the whole as a '
    'referee would, and accepts the draft or asks for a revision.')
DELIVER = actions.Action(
    'deliver', actions.NONE,
    'Builds the PDF of the draft that the verifier accepted, writes the '
    'README from the records, and delivers the paper\'s folder. No agent '
    'runs.')


@dataclasses.dataclass(frozen=True)
class WriteupOptions:
    """A write-up (module docstring).

    Attributes:
        domain: The domain of the paper.
        name: The name of the paper's folder.
        results: The results that the paper covers, in its order; empty
            for a Comparator to pick them.
        title: The paper's title, with ``results``.
        drafts: The most drafts that a writer makes, from the start or
            from the last notes on.
        notes: What a person who read the last draft asks for, each a
            text; empty for nothing.
        cap: The weighted tokens that the task's runs may use over every
            start of the command, or None.
        deliver: How far delivery goes (``delivery.LEVELS``). The paper's
            branch is always made, on this machine.
        permission: The permission level of the runs, or None.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        update: Write the new version of the published paper (module
            docstring, "A new version of a published paper").
    """
    domain: str
    name: str
    results: tuple[str, ...] = ()
    title: str = ''
    drafts: int = DRAFTS
    notes: tuple[str, ...] = ()
    cap: float | None = None
    deliver: str = delivery.COMMIT
    permission: str | None = None
    allow_unlocked: bool = False
    update: bool = False


@dataclasses.dataclass(frozen=True)
class WriteupOutcome:
    """What ``auto-writeup`` did.

    Attributes:
        name: The name of the paper's folder.
        title: The paper's title, '' before a Comparator gave one.
        results: The results that the paper covers.
        branch: The paper's branch, '' before the first draft.
        commit: The last commit on it.
        drafts: Each draft: its ``run_id``, its ``commit``, the ``digest``
            of the writer's files and its ``problems``.
        reviews: Each verifier's run that was read, and each time that a
            person asked for a revision: its ``run_id``, ``operator`` for
            a person, the ``commit`` and ``digest`` of the draft, its
            ``verdict`` and its ``notes``.
        delivered: The paper as delivered: its ``branch``, ``commit``,
            ``sha256`` and ``pull_request``; None before.
        steps: Every step of the task.
        used: The weighted tokens that the task has used.
        ended: Why this invocation ended.
        paused: Whether the pause switch ended it.
    """
    name: str
    title: str
    results: tuple[str, ...]
    branch: str
    commit: str
    drafts: tuple[dict, ...]
    reviews: tuple[dict, ...]
    delivered: dict | None
    steps: tuple[dict, ...]
    used: float
    ended: str
    paused: bool = False


def state_path(root: pathlib.Path, name: str) -> pathlib.Path:
    """Returns the file that keeps the record of a write-up."""
    return root / paths.RUNS_DIR / STATE_DIR / f'{name}.json'


def branch_of(name: str) -> str:
    """Returns the branch of a paper."""
    return BRANCH_PREFIX + name


def _load(root: pathlib.Path, options: WriteupOptions, base: str) -> dict:
    try:
        found = json.loads(
            state_path(root, options.name).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    if not isinstance(found, dict) or found.get('domain') != options.domain:
        found = {'name': options.name, 'domain': options.domain, 'base': base}
    for key, empty in (('results', []), ('drafts', []), ('reviews', []),
                       ('asked', []), ('steps', []), ('run_ids', [])):
        if not isinstance(found.get(key), list):
            found[key] = empty
    for key in ('title', 'why', 'chosen_by', 'commit'):
        if not isinstance(found.get(key), str):
            found[key] = ''
    return found


def _load_update(root: pathlib.Path, options: WriteupOptions,
                 repository: delivery.Repository, base: str) -> dict:
    """Returns the record of the new version of a published paper
    (``writeup_update``).

    The record of a task that updates the folder as it is now goes on; any
    other record of the paper is kept beside it, and a new task starts.

    Raises:
        PipelineError: If there is nothing to update.
    """
    name = options.name
    found = _load(root, options, base)
    if ((found.get('update') or
         {}).get('tree') == writeup_update.tree(repository, name)):
        return found
    begun = writeup_update.begin(root, repository, name, options.domain,
                                 branch_of(name),
                                 bool(options.notes or options.results))
    path = state_path(root, name)
    if path.is_file():
        path.replace(
            path.with_name(f'{name}.{found.get("base", "")[:12]}.json'))
    state = _load(root, options, base)
    state.update(begun)
    if not (begun['update']['fresh'] or options.results):
        writeup_update.keep(state)
    return state


def _ask(state: dict, name: str, notes: Sequence[str]) -> None:
    """Takes what a person who read the last draft asks for (module
    docstring, "The menu").

    The notes that were taken last are not taken twice, so that a command
    that was interrupted goes on when it is run again.

    Raises:
        PipelineError: If there is no draft.
    """
    asked = state['asked']
    if asked and asked[-1]['notes'] == list(notes):
        return
    update = state.get('update')
    if not state['drafts'] and update:
        # They are notes on the published version, which the first draft
        # revises, even where a Comparator kept its results.
        asked.append({'drafts': 0, 'notes': list(notes)})
        if state.pop('unchanged', None) and not state['results']:
            writeup_update.keep(state)
        return
    if not state['drafts']:
        raise pipeline.PipelineError(
            f'the paper {name} has no draft on this machine, so there is '
            'nothing to ask a revision of: leave --notes out')
    last = state['drafts'][-1]
    asked.append({'drafts': len(state['drafts']), 'notes': list(notes)})
    state['reviews'].append({
        'run_id': OPERATOR,
        'commit': last['commit'],
        'digest': last['digest'],
        'verdict': writeup_tasks.REVISE,
        'notes': list(notes)
    })
    for key in ('built', 'delivered'):
        state.pop(key, None)


@dataclasses.dataclass
class Task:
    """A write-up, as a task of the executor.

    Attributes:
        root: Repository root.
        options: The write-up.
        state: Its record.
        context: The context of its runs.
        repository: The repository.
        build_runner: Runs the tools of the build; tests replace it.
        halted: Why nothing but ``stop`` is on the menu for the rest of
            this invocation, or ''.
    """
    root: pathlib.Path
    options: WriteupOptions
    state: dict
    context: pipeline.Context
    repository: delivery.Repository
    build_runner: writeup_build.Runner = writeup_build.run_subprocess
    halted: str = ''

    @property
    def unit(self) -> str:
        """The paper, as the log names it."""
        return f'paper {self.state["name"]}'

    @property
    def branch(self) -> str:
        """The paper's branch: that of its new version for an update."""
        return self.state.get('branch') or branch_of(self.state['name'])

    def _save(self) -> None:
        path = state_path(self.root, self.state['name'])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(self.state, indent=2) + '\n',
                        encoding='utf-8')

    def used(self) -> float:
        """The weighted tokens that the runs of the task used, with the
        runs they started, over every start of the command."""
        runs = self.state['run_ids']
        return budget.spent(self.root,
                            [*runs, *unit_runs.descendants(self.root, runs)])

    def count(self, run_id: str) -> None:
        """Takes a run of the task: it counts toward the cap."""
        if run_id not in self.state['run_ids']:
            self.state['run_ids'].append(run_id)
        self._save()

    def keep(self, step: dict) -> None:
        """Records a step."""
        steps = self.state['steps']
        steps.append({'number': len(steps) + 1, **step})
        self._save()

    def _last(self) -> dict | None:
        drafts = self.state['drafts']
        return drafts[-1] if drafts else None

    def _drafts_left(self) -> int:
        """How many more drafts a writer may make."""
        asked = self.state['asked']
        before = asked[-1]['drafts'] if asked else 0
        return self.options.drafts - (len(self.state['drafts']) - before)

    def menu(self) -> list[actions.Offer]:
        """The actions allowed now (module docstring, "The menu")."""
        stop = actions.Offer(actions.STOP)
        state = self.state
        if self.halted or state.get('unchanged'):
            return [stop]
        delivered = state.get('delivered')
        if delivered:
            if delivery.LEVELS.index(
                    self.options.deliver) > delivery.LEVELS.index(
                        delivered.get('level', delivery.COMMIT)):
                return [
                    actions.Offer(DELIVER,
                                  now='the paper is built, and the command '
                                  'takes it further: '
                                  f'{self.options.deliver}.'), stop
                ]
            return [stop]
        if not state['results']:
            return [
                actions.Offer(COMPARE, now='the paper has no results yet.'),
                stop
            ]
        last = self._last()
        review = writeup_tasks.review_of(state, last) if last else None
        if last and not last['problems'] and review is None:
            return [
                actions.Offer(VERIFY,
                              now='the last draft passes the form check and '
                              'builds, and no verifier has read it.'), stop
            ]
        if state.get('built') or (review is not None and
                                  review['verdict'] == writeup_tasks.ACCEPT):
            return [
                actions.Offer(DELIVER,
                              now='the verifier accepted the last draft.'), stop
            ]
        if self._drafts_left() <= 0:
            return [stop]
        now = ('there is no draft yet.' if last is None else
               f'the last draft has {len(last["problems"])} problem(s) of '
               'form or of the build.' if last['problems'] else
               'a person asks for a revision of the last draft.'
               if review is not None and review['run_id'] == OPERATOR else
               'the verifier asks for a revision of the last draft.')
        return [actions.Offer(WRITE, now=now), stop]

    def default(self, menu: Sequence[actions.Offer]) -> actions.Decision:
        """The order of the module docstring."""
        for offer in menu:
            if offer.action.name != actions.STOP.name:
                return actions.Decision(
                    offer.action.name, {}, offer.now or
                    'the next step of the paper')
        if self.state.get('delivered'):
            why = 'the paper is delivered'
        elif self.state.get('unchanged'):
            why = self.state['unchanged']
        elif self.halted:
            why = self.halted
        elif self._drafts_left() <= 0:
            why = (f'after {len(self.state["drafts"])} draft(s) the paper '
                   'has not passed: run the command again with more drafts, '
                   'or look at what the last draft was told')
        else:
            why = 'nothing that costs tokens can start'
        return actions.Decision(actions.STOP.name, {}, why)

    def perform(self, decision: actions.Decision) -> str:
        """Carries out a step that passed the menu; returns what came of
        it, in a line."""
        steps = {
            COMPARE.name: self.compare,
            WRITE.name: self.write,
            VERIFY.name: self.verify,
            DELIVER.name: self.deliver
        }
        if decision.action not in steps:
            raise pipeline.PipelineError(
                f'{self.unit}: no action "{decision.action}"')
        return steps[decision.action]()

    def _halt(self, why: str) -> str:
        """Ends the invocation after this step, and says why."""
        self.halted = why
        self.context.log(f'{self.unit}: {why}')
        return why

    def _run(self, role: str, revision: str, task_of, after) -> str | None:
        """Runs a role in a fresh work tree of a revision.

        Args:
            role: The role.
            revision: The commit of the work tree.
            task_of: Returns the task from the tree, after anything that
                the run needs was put there.
            after: Called with the tree once the run has ended well,
                before the tree goes.

        Returns:
            The run, or None if it did not start or failed: the invocation
            is then halted.
        """
        try:
            with seal_solutions.fresh_tree(self.root, self.repository,
                                           revision) as tree:
                record = pipeline.run_role(
                    dataclasses.replace(self.context, root=tree), role,
                    task_of(tree))
                pipeline.keep_runs(tree, self.root, record.run_id)
                self.count(record.run_id)
                if record.ok:
                    after(tree)
        except pipeline.NOT_RUN as error:
            self._halt(f'the {role} did not run: {error}')
            return None
        if not record.ok:
            self._halt(f'the run {record.run_id} of the {role} ended with '
                       f'status "{record.status}"')
            return None
        return record.run_id

    def compare(self) -> str:
        """Has a Comparator pick the results and the title, or those of the
        new version of a published paper."""
        update = self.state.get('update')
        candidates = [
            row.result for row in writeup_tasks.compare_rows(
                self.root, self.state['domain'], update)
        ]
        run_id = self._run(
            WRITER, self.state['base'], lambda tree: writeup_tasks.compare_task(
                tree, self.state['domain'], self.state['name'], update),
            lambda tree: None)
        if run_id is None:
            return self.halted
        chosen, wrong = writeup_tasks.parse_selection(
            writeup_tasks.read_json(self.root, run_id,
                                    writeup_tasks.SELECTION_NAME), candidates)
        if chosen is None:
            return self._halt(f'what the Comparator of run {run_id} wrote is '
                              'not used: ' + '; '.join(wrong))
        if update and not self.state['asked'] and (
                chosen['results'], chosen['title']) == (update['results'],
                                                        update['title']):
            self.state['unchanged'] = (
                f'the Comparator of run {run_id} keeps the paper as it is: '
                f'{chosen["why"]}')
            self._save()
            return self.state['unchanged']
        self.state.update(chosen, chosen_by=run_id)
        self._save()
        return (
            f'{len(chosen["results"])} result(s) for "{chosen["title"]}": ' +
            ', '.join(chosen['results']))

    def _facts(self, **fields) -> writeups.Facts:
        state = self.state
        return writeups.Facts(name=state['name'],
                              title=state['title'],
                              domain=state['domain'],
                              results=tuple(state['results']),
                              **fields)

    def _prepare(self, tree: pathlib.Path) -> list[str]:
        """Writes into a tree what code writes of a paper that is not
        built, its frame, its bibliography and its README; returns the keys
        of the bibliography."""
        state = self.state
        found, _ = writeups.rows(tree, state['domain'], state['results'])
        top = tree / writeups.folder(state['name'])
        bib, keys = writeup_build.prepare(top, tree, state['title'],
                                          state['domain'], state['results'])
        facts = self._facts(
            bibliography=hashlib.sha256(bib.encode('utf-8')).hexdigest())
        (top / writeups.README_NAME).write_text(writeups.readme(found, facts),
                                                encoding='utf-8')
        return keys

    def _read(self, tree: pathlib.Path) -> dict[str, str]:
        """Reads the writer's files out of the tree of its run: the plain
        ``.tex`` files of the paper's ``latex/``, and nothing that a link
        leads to.

        Raises:
            writeups.WriteupError: If the folder is not where it was, or a
                file cannot be taken.
        """
        inside = f'{writeups.folder(self.state["name"])}/{writeups.LATEX_DIR}'
        latex = tree / inside
        if latex.resolve() != tree.resolve() / inside:
            raise writeups.WriteupError(
                f'{inside} is not a plain folder of the work tree')
        return writeups.writer_files(latex)

    def _trial(self, tree: pathlib.Path) -> list[str]:
        """Builds the paper of a tree to try it; returns why it does not
        build or does not pass the check of its PDF, if so."""
        state = self.state
        latex = tree / writeups.folder(state['name']) / writeups.LATEX_DIR
        try:
            built = writeup_build.build(latex, state['title'], state['results'],
                                        self.build_runner, self.context.environ)
            writeup_build.check_pdf(built.pdf, self.root, state['title'],
                                    self.build_runner, self.context.environ)
        except writeup_build.BuildError as error:
            return [str(error)]
        return []

    def _draft(self, head: str, texts: Mapping[str, str],
               wrong: Sequence[str]) -> dict[str, Any]:
        """Commits a draft on top of ``head``, in a tree of its own: what
        code writes of the paper, and the writer's files as they were read.

        Nothing else of the writer's run reaches the commit, since the
        tree of that run is not the one committed. A run whose files could
        not be read leaves no commit: the branch stays at ``head``.

        Args:
            head: The commit that the writer's run started on.
            texts: The writer's files.
            wrong: Why the files could not be read, if they could not.

        Returns:
            The draft: its ``commit``, the ``digest`` of the writer's
            files and its ``problems``, of form and of the build.
        """
        name = self.state['name']
        wrong = list(wrong)
        if wrong:
            return {
                'commit': head,
                'digest': writeups.source_digest({}),
                'problems': wrong
            }
        with seal_solutions.fresh_tree(self.root, self.repository,
                                       head) as tree:
            latex = tree / writeups.folder(name) / writeups.LATEX_DIR
            for path in latex.glob('*.tex') if latex.is_dir() else ():
                path.unlink()
            # The PDF of a paper that a person asked to have written again.
            (latex.parent / writeups.PDF_NAME).unlink(missing_ok=True)
            keys = self._prepare(tree)
            for file_name, text in texts.items():
                if writeups.is_source_name(file_name):
                    (latex / file_name).write_text(text, encoding='utf-8')
            wrong += writeups.tex_problems(texts, self.state['results'], keys)
            if not wrong:
                wrong += self._trial(tree)
            commit = self.repository.in_tree(tree).commit(
                f'Draft paper {name}', [writeups.folder(name)])
        return {
            'commit': commit or head,
            'digest': writeups.source_digest(texts),
            'problems': wrong
        }

    def write(self) -> str:
        """Has a writer write the next draft, checks it and commits it."""
        head = self.state['commit'] or self.state['base']
        if not self.state['commit'] and self.repository.git(
                'branch', '--list', self.branch):
            return self._halt(
                f'the branch {self.branch} exists, and the record of the '
                'paper knows no draft: delete the branch, or give the paper '
                'another name')
        taken: dict[str, Any] = {'texts': {}, 'wrong': []}

        def task_of(tree: pathlib.Path) -> str:
            self._prepare(tree)
            return writeup_tasks.write_task(tree, self.state)

        def after(tree: pathlib.Path) -> None:
            try:
                taken['texts'] = self._read(tree)
            except writeups.WriteupError as error:
                taken['wrong'] = [str(error)]

        run_id = self._run(WRITER, head, task_of, after)
        if run_id is None:
            return self.halted
        try:
            draft = self._draft(head, taken['texts'], taken['wrong'])
        except delivery.DeliveryError as error:
            return self._halt(f'the draft of run {run_id} was not committed: '
                              f'{error}')
        self.repository.git('branch', '-f', self.branch, draft['commit'])
        self.state['commit'] = draft['commit']
        self.state['drafts'].append({'run_id': run_id, **draft})
        self._save()
        number = len(self.state['drafts'])
        if draft['problems']:
            return (
                f'draft {number} has {len(draft["problems"])} problem(s): ' +
                '; '.join(draft['problems']))[:600]
        return f'draft {number} passes the form check and builds'

    def verify(self) -> str:
        """Has a verifier read the last draft."""
        last = self._last() or {}
        found: dict[str, Any] = {}

        def task_of(tree: pathlib.Path) -> str:
            latex = (tree / writeups.folder(self.state['name']) /
                     writeups.LATEX_DIR)
            found['keys'] = writeups.cited(writeups.writer_files(latex))
            return writeup_tasks.verify_task(tree, self.state, found['keys'])

        run_id = self._run(VERIFIER, last['commit'], task_of, lambda tree: None)
        if run_id is None:
            return self.halted
        verdict, wrong = writeup_tasks.parse_verdict(
            writeup_tasks.read_json(self.root, run_id,
                                    writeup_tasks.VERDICT_NAME),
            self.state['results'], found['keys'])
        if verdict is None:
            return self._halt(f'what the verifier of run {run_id} wrote is '
                              'not used: ' + '; '.join(wrong))
        self.state['reviews'].append({
            'run_id': run_id,
            'commit': last['commit'],
            'digest': last['digest'],
            **verdict
        })
        self._save()
        if verdict['verdict'] == writeup_tasks.ACCEPT:
            return 'the verifier accepts the draft'
        return (f'the verifier asks for a revision, with '
                f'{len(verdict["notes"])} note(s)')

    def _build(self) -> str | None:
        """Builds the paper that the verifier accepted, in a commit on top
        of the draft, and records it; returns why not, if not."""
        state = self.state
        last = self._last() or {}
        review = writeup_tasks.review_of(state, last) or {}
        name = state['name']
        facts = self._facts(verifier=review['run_id'],
                            commit=last['commit'],
                            source=last['digest'],
                            runs=writeup_update.runs(state, state['run_ids']))
        try:
            with seal_solutions.fresh_tree(self.root, self.repository,
                                           last['commit']) as tree:
                written = writeup_build.write(tree, facts, self.build_runner,
                                              self.context.environ)
                if not written.verifier:
                    raise writeup_build.BuildError(
                        'the source of the commit is not what the verifier '
                        'read')
                commit = self.repository.in_tree(tree).commit(
                    f'Build paper {name}', [writeups.folder(name)])
        except (writeup_build.BuildError, delivery.DeliveryError) as error:
            return f'the paper was not built: {error}'
        self.repository.git('branch', '-f', self.branch, commit)
        state['commit'] = commit
        state['built'] = {
            'commit': commit,
            'sha256': written.sha256,
            'numbers': dict(written.numbers),
            'verifier': written.verifier,
            'read': written.commit
        }
        self._save()
        return None

    def deliver(self) -> str:
        """Builds the paper that the verifier accepted, once, and delivers
        it as far as the command says."""
        state = self.state
        if not state.get('built'):
            why = self._build()
            if why:
                return self._halt(why)
        built = state['built']
        before = state.get('delivered') or {}
        body = _pull_request_body(self.root, state)
        subject = ('Update the paper'
                   if state.get('update') else 'Add the paper')
        try:
            delivered = delivery.publish(self.repository, self.options.deliver,
                                         self.branch, [built['commit']],
                                         f'{subject} {state["name"]}', body)
            if delivered.pull_request and state['asked']:
                # The pull request may be that of the paper as it was.
                self.repository.edit_pull_request(self.branch, body)
        except delivery.DeliveryError as error:
            return self._halt(
                f'the paper is built, on {self.branch}, and was not '
                f'delivered: {error}. Run the command again to deliver it')
        pull_request = delivered.pull_request or before.get('pull_request')
        where = pull_request or self.branch
        state['delivered'] = {
            'branch': self.branch,
            'commit': built['commit'],
            'sha256': built['sha256'],
            'pull_request': pull_request,
            'level': self.options.deliver
        }
        self._save()
        if not before:
            inbox.add(
                self.root, self.unit,
                ('A new version of the paper' if state.get('update') else
                 'The paper') + f' "{state["title"]}" is written, on {where}: '
                f'{len(state["results"])} result(s), accepted by the '
                f'verifier of run {built["verifier"]}, an agent.',
                'Your reading. Everything a paper says is public text, and '
                'below the review level human no result in it is final.',
                'It stays on its branch.')
        return f'the paper is on {where}, paper.pdf sha256 {built["sha256"]}'

    def digest(self) -> str:
        """The state of the task, in a few lines."""
        state = self.state
        return '\n'.join([
            f'The paper `{state["name"]}` of the domain `{state["domain"]}`: '
            f'{len(state["results"])} result(s), {len(state["drafts"])} '
            f'draft(s), {len(state["reviews"])} review(s)' +
            (', delivered.' if state.get('delivered') else '.')
        ]) + '\n'


def _pull_request_body(root: pathlib.Path, state: Mapping[str, Any]) -> str:
    """The description of the pull request of a paper that is built."""
    built = state['built']
    update = state.get('update')
    rows, _ = writeups.rows(root, state['domain'], state['results'])
    lines = [
        ('A new version of the paper' if update else 'The paper') +
        f' "{state["title"]}", written by the write-up pipeline '
        f'(`python -m loopgt auto-writeup' + (' --update' if update else '') +
        f'`), in `{writeups.folder(state["name"])}/`.'
    ]
    if update:
        lines += [
            '', f'It revises the version of commit `{update["commit"]}`, '
            'which covered ' +
            ', '.join(f'`{result}`' for result in update['results']) + '.' +
            (f' What changes: {state["why"]}' if state.get('why') else '')
        ]
    lines += [
        '', '| Theorem | Result | Trust level | Review level |',
        '|---|---|---|---|'
    ]
    lines += [
        f'| {built["numbers"].get(row.result, "-")} | `{row.result}` | '
        f'{row.trust} | {row.review} |' for row in rows
    ]
    lines += [
        '', f'*   `paper.pdf`: sha256 `{built["sha256"]}`, built from `latex/` '
        'of this branch. What each theorem rests on is in the `README.md` '
        'beside it.',
        f'*   Read by the paper verifier of run `{built["verifier"]}`, an '
        f'agent, against the Lean statements of commit `{built["read"]}`.' +
        ('' if state['asked'] else ' No person has read it.'),
        '*   Everything a paper says is public text: it merges when a '
        'person has read it. Below the review level `human` no result in '
        'it is final, and its `README.md` says so.'
    ]
    return '\n'.join(lines) + '\n'


def _check(root: pathlib.Path, options: WriteupOptions,
           environ: Mapping[str, str]) -> None:
    """Refuses a write-up that cannot start.

    Raises:
        PipelineError: See ``auto_writeup``.
    """
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'auto-writeup starts agents and commits a PDF, so the operator '
            'runs it, never an agent from inside its run')
    for problem in (writeups.name_problem(options.name),
                    writeups.title_problem(options.title)
                    if options.results else None):
        if problem:
            raise pipeline.PipelineError(problem)
    if options.title and not options.results:
        raise pipeline.PipelineError(
            'a title comes with the results: give --results, or leave both '
            'to the Comparator')
    if not all(note.strip() for note in options.notes):
        raise pipeline.PipelineError('a note is a text')
    if options.drafts < 1:
        raise pipeline.PipelineError('drafts is a number from 1')
    if options.cap is not None and options.cap <= 0:
        raise pipeline.PipelineError('a cap is above 0')
    if options.deliver not in delivery.LEVELS:
        raise pipeline.PipelineError(
            f'unknown delivery level "{options.deliver}"')
    writeup_update.check(root, options.name, options.domain, options.update)
    if options.results:
        _, wrong = writeups.rows(root, options.domain, options.results)
        if wrong:
            raise pipeline.PipelineError(
                'a paper cannot cover these results: ' + '; '.join(wrong))
    elif not writeups.candidates(root, options.domain):
        raise pipeline.PipelineError(
            f'the domain {options.domain} has no result that a paper may '
            'cover: one that a machine checked, on a sealed or frozen '
            'specification')


def auto_writeup(
        root: pathlib.Path,
        options: WriteupOptions,
        environ: Mapping[str, str] | None = None,
        executor: runner.Executor = runner.run_subprocess,
        git_runner: delivery.Runner = delivery.run_subprocess,
        build_runner: writeup_build.Runner = writeup_build.run_subprocess,
        log: pipeline.Log = pipeline.log_to_stderr) -> WriteupOutcome:
    """Writes a paper about results of a domain (module docstring).

    Args:
        root: Repository root, a clean work tree on ``main``.
        options: The write-up.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git and gh in tests.
        build_runner: Replaces the tools of the build in tests.
        log: Receives progress lines.

    Returns:
        The outcome.

    Raises:
        PipelineError: If this runs inside an agent's run, the options do
            not fit, the paper's folder exists, or for an update does not
            or has nothing to update, the paper cannot cover a result that
            the operator named, the domain has none that a paper may
            cover, a tool of the build is missing, or HEAD is not on
            ``main``.
        delivery.DeliveryError: If the work tree has uncommitted changes.
        run_record.RunRefusedError: If a role would run at a permission
            level that a headless run cannot work at.
    """
    environ = os.environ if environ is None else environ
    _check(root, options, environ)
    if build_runner is writeup_build.run_subprocess:
        missing = writeup_build.missing_tools()
        if missing:
            raise pipeline.PipelineError('the build of a paper needs ' +
                                         ' and '.join(missing) +
                                         ', which this machine does not have')
    repository = delivery.Repository(root, git_runner)
    if repository.branch() != delivery.DEFAULT_BRANCH:
        raise pipeline.PipelineError(
            f'start auto-writeup on {delivery.DEFAULT_BRANCH}: the paper is '
            'a pull request against it')
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ=environ,
                                    executor=executor,
                                    log=log,
                                    roles=(WRITER, VERIFIER))
    head = repository.git('rev-parse', 'HEAD')
    state = (_load_update(root, options, repository, head)
             if options.update else _load(root, options, head))
    if options.results and not state['results']:
        state.update(results=list(options.results),
                     title=options.title,
                     chosen_by=OPERATOR)
    elif options.results and (list(options.results) != state['results'] or
                              options.title != state['title']):
        raise pipeline.PipelineError(
            f'the record of the paper {options.name} has other results or '
            f'another title: "{state["title"]}", ' +
            ', '.join(state['results']) + '. Leave --results and --title out '
            'to go on with it, or delete ' +
            str(state_path(root, options.name).relative_to(root)) +
            ' and the branch ' +
            (state.get('branch') or branch_of(options.name)) +
            ' to start again')
    if options.notes:
        _ask(state, options.name, options.notes)
    task = Task(root, options, state, context, repository, build_runner)
    ended = executor_lib.run(task, root, cap=options.cap, log=log)
    return WriteupOutcome(name=options.name,
                          title=state['title'],
                          results=tuple(state['results']),
                          branch=task.branch if state['commit'] else '',
                          commit=state['commit'],
                          drafts=tuple(state['drafts']),
                          reviews=tuple(state['reviews']),
                          delivered=state.get('delivered'),
                          steps=tuple(state['steps']),
                          used=task.used(),
                          ended=ended.why,
                          paused=ended.paused)
