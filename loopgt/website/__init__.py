"""The public site: static pages generated from the records of the repository.

``python -m loopgt site --out DIR`` writes the site. It reads the
records, their git history, ``docs/method.md`` and ``agents/prompts/join.md``,
and nothing else: no agent and no network. The same commit gives the same
bytes, so every date comes from git and every order is fixed. No page makes a
request to another host.

How a build goes:

*   ``corpus`` reads the models (``models``), the results (``results``) with
    their history (``history``, over ``gitlog``), and the source records of
    both, which ``papers`` merges into one table of papers and ``relations``
    turns into how each result relates to each paper.
*   ``pages``, ``paper_page``, ``result_page`` and ``model_page`` write the
    pages with ``markup`` and the shell of ``layout``; ``graph`` draws the
    picture at the top of a paper's page, ``markdown`` renders the documents
    that agents wrote, ``search_index`` and ``feed`` write the search index
    and the Atom feed, and ``agents`` writes what an agent reads:
    ``llms.txt``, the index of the questions and a card per question.
*   ``build`` puts the files together, and ``links`` finds internal links that
    lead nowhere.

The site adds no judgement of its own. It shows relations between papers and
results only as the records state them, in the fixed words of ``wording``,
which also holds every other sentence of the pages, the name of the site and
the address of the repository.
"""
