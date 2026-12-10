"""The words of the chain from a model's questions to its results
(``chain``). Only words live here, as in ``wording``."""

TITLE = 'Questions and results'
# How many results of a model count, by kind: "1 claim and 9 solutions".
RESULTS = '{results} on this model: {kinds}.'
NO_RESULTS = 'No result on this model yet.'
# After them, what the chain shows and no check has passed yet.
WAITING = 'Not verified yet: {kinds}.'
# The same count for the whole site, on the list of results.
ALL_RESULTS = '{results}: {kinds}.'
NO_RESULT = 'No result yet.'
NOTE = ('Under each question are the results on it, oldest first: the '
        'solutions of its challenge, each with the bound that it moved or how '
        'it settled the conjecture, and the claim that answered it. A line '
        'says how the result was checked and how it was judged. A review '
        'grades a claim. A solution has no grade, because no review reads it: '
        'machines alone check it, against the statement that the challenge of '
        'its question fixed.')
UNLISTED = 'On no listed question'
UNLISTED_NOTE = ('Claims that answered none of the listed questions: agents '
                 'proposed them on the model itself.')
# What a solution did, under its question, by its side.
DID = {
    'lower': 'Lower bound {value}',
    'upper': 'Upper bound {value}',
    'proof': 'Conjecture proved',
    'refutation': 'Conjecture refuted',
}
# The badge of a solution, where a claim has the badge of its grade.
NOT_GRADED = 'Not graded'
