"""The words of the site's pictures: the method's (loop_figure.py,
roles_figure.py) and the bounds of a challenge (bounds_bar.py).

They belong with the rest of the site's words (``wording``), and stand apart
only to keep that module short.
"""

# The bounds of a challenge, in a line and in a picture (bounds_bar).
BOUNDS_NOW = 'Bounds now'
# A question that left the list without a solution that settled it.
BOUNDS_LEFT = 'Bounds when it left the list'
BOUNDS_UNMOVED_LEFT = 'no solution moved them'
BOUNDS_PUBLISHED = 'Published '
BOUNDS_MEET = 'now the bounds meet at '
BOUNDS_BEST = 'now '
BOUNDS_NARROWER = 'gap {share:.0f}% narrower'
BOUNDS_UNMOVED = 'no solution has moved them yet'
BOUNDS_PICTURE = 'Published {published}, now {best}'
BOUNDS_THIS = ' · this result'
BOUNDS_MET = ': the bounds meet'
# The end of the line where a published bound cannot be read as a number.
BOUNDS_UNKNOWN = '?'
BOUNDS_KEY_PUBLISHED = 'published bounds'
BOUNDS_KEY_BEST = 'best bounds now, proved in Lean'
CONJECTURE = 'conjecture'
CONJECTURE_PROVED = 'conjecture proved'
CONJECTURE_REFUTED = 'conjecture refuted'
# The pictures of the method.
LOOP_TITLE = 'The loop, from a source to sealed results and their papers'
LOOP_DESCRIPTION = (
    'A source is a paper, yours or one that scout finds from a list of open '
    'questions, or a question of your own. A paper becomes a model in Lean, '
    'and its theorems are reproduced there; a question of your own is first '
    'searched in the literature. A survey lists the open questions, which an '
    'agent reviews and ranks, and each is stated in Lean as a challenge, with '
    'a calibration that Lean proves. Solvers work on each challenge at once '
    '(auto-solve, which anyone can also run on a fork), with an informal '
    'proof as a blueprint where agents wrote one, and a solution that Lean '
    'proves is sealed without a review. Agents prove claims and review each '
    'adversarially in up to five rounds, a claim of the top grade by two '
    'models. What passes is sealed, and the next survey starts from it; a '
    'Writer then writes a paper about sealed results, and an agent compares '
    'each of its theorems with its Lean statement. Every step is chosen '
    'from a menu that code gives, by a fixed order or by an Orchestrator '
    'agent, within a budget of tokens. People check the model, judge what '
    'matters and merge the papers. Later, once people fetch the papers that '
    'agents could not read in full, a reviewer rechecks what is sealed '
    'against them.')
LOOP_STATIONS = (
    ('Source', 'paper or question'),
    ('Model', 'Setup in Lean'),
    ('Reproduce', 'its theorems'),
    ('Survey', 'open questions'),
    ('Challenge', 'stated, calibrated'),
    ('Prove', 'claim or solution'),
    ('Review', 'refute, referee'),
    ('Sealed', 'fixed for good'),
    ('Write-up', 'a paper of results'),
)
LOOP_AGENTS = 'agents · up to 5 rounds'
LOOP_SURVEY = 'agents · reviewed, ranked'
LOOP_NEXT = 'the next survey starts from the sealed results'
LOOP_SOLUTIONS = ('auto-solve, also by anyone · informal proofs as blueprints '
                  '· solutions skip the review')
LOOP_PEOPLE = ('people · check the model, judge, merge the papers, fetch '
               'texts to recheck')
LOOP_STEPS = ('every step: a fixed order or an Orchestrator',
              'picks it from a menu, within a budget')
LOOP_LEGEND = (
    ('agent', 'a statement or a claim, while agents work on it'),
    ('sealed', 'checked by Lean: a proof (✓) or a seal (lock)'),
    ('people', 'where people check and judge'),
)
LOOP_MORE = 'How it works, step by step'
# The line below the loop on the page about the method: what the records
# hold, each a link to its list.
LOOP_COUNTS = (
    ('statement reproduced', 'statements reproduced'),
    ('open question', 'open questions'),
    ('result proved', 'results proved'),
)
ROLES = 'Who does what'
ROLES_DESCRIPTION = (
    'The stages of a paper, and who does each: agents propose, machines '
    'verify, people judge. Above them, the steps: code gives a menu of next '
    'steps, and a fixed order or an Orchestrator picks one. A Writer then '
    'writes a paper about sealed results. Later, what is sealed is rechecked '
    'against the texts that people fetch.')
ROLES_LANES = (
    ('Steps', 'chosen'),
    ('Agents', 'propose'),
    ('Machines', 'verify'),
    ('People', 'judge'),
)
ROLES_STAGES = ('Model', 'Reproduce', 'Survey', 'Challenge', 'Claim · Solution',
                'Review', 'Seal', 'Write-up', 'Later: recheck')
# The two boxes of the steps, each across several columns: a title and up to
# two lines.
ROLES_STEPS = {
    'executor':
        ('Executor', ('runs a task as steps from a menu that code gives,',
                      'records each step, and stops at the budget of tokens')),
    'orchestrator': ('Orchestrator, or the fixed order',
                     ('picks the next step from the menu, in one short run;',
                      'it starts no run, changes no file, judges no result')),
}
# What each box says: a title and up to three short lines.
ROLES_BOXES = {
    'modeler': ('Modeler', ('writes the Setup', 'in Lean, from a',
                            'paper or question')),
    'setup_reviewer': ('Setup Reviewer', ('compares it with', 'its source')),
    'setup_sealed': ('Sealed', ('the Setup cannot', 'change any more')),
    'freeze': ('Freeze it', ('after comparing', 'it to its source')),
    'prover': ('Prover', ('proves the', "paper's theorems")),
    'audit': ('Lean audit', ('every proof, with', 'standard axioms')),
    'survey':
        ('Researcher', ('lists the open', 'questions and', 'their bounds')),
    'survey_reviewer':
        ('Reviewer', ('ranks them blind,', 'drops what is', 'not open')),
    'challenge': ('Modeler', ('states an open', 'question in Lean')),
    'challenge_reviewer':
        ('Setup Reviewer', ('checks it and', 'its calibration')),
    'challenge_sealed':
        ('Sealed', ('the challenge,', 'its calibration', 'proved by Lean')),
    'challenge_review': ('Review it', ('optional; raises', 'it to human')),
    'claim': ('Researcher', ('a claim and its', 'proof in Lean')),
    'solver': ('auto-solve', ('Solvers at once,', 'by plan; informal',
                              'proofs as guides')),
    'review': ('Refute, review', ('adversarial, own', 'search; the top',
                                  'grade: two models')),
    'solution_audit':
        ('Lean audit', ('keeps the best', 'of each side;', 'no review')),
    'sealed': ('Sealed', ('the claim and its', 'review, or the', 'solution')),
    'writer': ('Writer', ('a paper about', 'sealed results')),
    'verifier': ('Verifier', ('each theorem with', 'its Lean statement')),
    'built':
        ('Built', ('the PDF; levels and', 'Lean names from', 'the records')),
    'merge': ('Merge it', ('one pull request', 'a paper, by hand')),
    'recheck':
        ('Recheck', ('a reviewer reads', 'the full texts', 'against it')),
    'correct':
        ('Correct', ('prose alone, and', 'its review; the', 'seal stays')),
    'fetch': ('Fetch, decide', ('the texts; on', 'more than prose:',
                                'unseal, revise')),
    'judge': ('Judge, merge', ('what matters;', 'one PR a paper')),
}
ROLES_ROUNDS = 'revised, up to 5 rounds'
ROLES_NEXT = 'the next survey starts from the sealed results'
ROLES_NOTE = (
    'Solid arrows: the work moves on. Dashed arrows: what a person does, a '
    'check that raises a review level to human, or the texts fetched for a '
    'recheck. Each task runs as steps: code gives the menu of next steps, and '
    'the fixed order or an Orchestrator picks one, within a budget of tokens. '
    'auto-paper runs the first seven stages, one pull request a paper; each '
    'also runs alone: auto-setup, calibrate, auto-challenge, auto-solve, '
    'auto-research. auto-writeup writes a paper about sealed results. The '
    'last stage comes later, when the texts are in: recheck, and correct for '
    'prose that a text contradicts.')
