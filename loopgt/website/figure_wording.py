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
LOOP_TITLE = 'The loop, from a paper to sealed results'
LOOP_DESCRIPTION = (
    'A paper, yours or one that scout finds from a list of open questions, '
    'becomes a model in Lean, and its theorems are reproduced there. A survey '
    'lists its open questions, which an agent reviews and ranks, and each is '
    'stated in Lean as a challenge, with a calibration that Lean proves. '
    'Solvers work on each challenge at once (auto-solve, which anyone can '
    'also run on a fork), and a solution that Lean proves is sealed without a '
    'review. Agents prove claims and review each adversarially in up to five '
    'rounds, a claim of the top grade by two models. What passes is sealed, '
    'and the next survey starts from it. People check the model and judge '
    'what matters. Later, once people fetch the papers that agents could not '
    'read in full, a reviewer rechecks what is sealed against them: prose '
    'that a text contradicts is corrected and reviewed, and anything more '
    'goes to a person, who may unseal and revise it.')
LOOP_STATIONS = (
    ('Paper', 'yours, or scout'),
    ('Model', 'Setup in Lean'),
    ('Reproduce', 'its theorems'),
    ('Survey', 'open questions'),
    ('Challenge', 'stated, calibrated'),
    ('Prove', 'claim or solution'),
    ('Review', 'refute, referee'),
    ('Sealed', 'fixed for good'),
)
LOOP_AGENTS = 'agents · up to 5 rounds'
LOOP_SURVEY = 'agents · reviewed, ranked'
LOOP_NEXT = 'the next survey starts from the sealed results'
LOOP_SOLUTIONS = 'auto-solve, also by anyone · solutions skip the review'
LOOP_PEOPLE = 'people · check the model, judge, fetch papers to recheck'
LOOP_RECHECK = ('recheck', 'later')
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
    'verify, people judge. Later, what is sealed is rechecked against the '
    'texts that people fetch.')
ROLES_LANES = (
    ('Agents', 'propose'),
    ('Machines', 'verify'),
    ('People', 'judge'),
)
ROLES_STAGES = ('Model', 'Reproduce', 'Survey', 'Challenge', 'Claim · Solution',
                'Review', 'Seal', 'Later: recheck')
# What each box says: a title and up to three short lines.
ROLES_BOXES = {
    'modeler': ('Modeler', ('writes the Setup', 'in Lean')),
    'setup_reviewer': ('Setup Reviewer', ('compares it with', 'the paper')),
    'setup_sealed': ('Sealed', ('the Setup cannot', 'change any more')),
    'freeze': ('Freeze it', ('after comparing', 'it to the paper')),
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
    'solver': ('auto-solve', ('Solvers at once;', 'in a paper, or by',
                              'anyone on a fork')),
    'review': ('Refute, review', ('adversarial, own', 'search; the top',
                                  'grade: two models')),
    'solution_audit':
        ('Lean audit', ('keeps the best', 'of each side;', 'no review')),
    'sealed': ('Sealed', ('the claim and its', 'review, or the', 'solution')),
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
    'recheck. auto-paper runs the first seven stages in order, one pull '
    'request a paper; each also runs alone: auto-setup, calibrate, '
    'auto-challenge, auto-solve, auto-research. The last comes later, when '
    'the texts are in: recheck, and correct for prose that a text '
    'contradicts.')
