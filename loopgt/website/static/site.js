// The theme, the search of the site, the filters of the list of papers, the
// buttons that copy a line for an agent, and the sections of the header where
// they scroll sideways.
// Everything works on files that were built with the site; nothing is sent
// anywhere.
//
// The page loads this script in its head, without `defer`, so that a theme
// the reader chose applies before anything is shown: the light theme, or the
// dark one, would otherwise flash first. The rest waits for the document.
//
// The panel under the search box of every page searches as the reader types.
// It fetches the index once, on the first keystroke. The list of papers shows
// the same results in full for a query in its address, `?q=`.
'use strict';

/** The themes in the order of the button; `system` follows the reader's. */
const THEMES = ['system', 'light', 'dark'];
/** Where the choice is kept, in this browser only. */
const THEME_KEY = 'theme';

/**
 * Returns the theme after a theme, in the order of the button.
 * @param {string} theme
 * @return {string}
 */
function nextTheme(theme) {
  return THEMES[(THEMES.indexOf(theme) + 1) % THEMES.length];
}

/**
 * Returns the theme the reader chose, or `system`.
 * @return {string}
 */
function chosenTheme() {
  try {
    const theme = localStorage.getItem(THEME_KEY);
    return THEMES.includes(theme) ? theme : 'system';
  } catch (error) {
    return 'system';
  }
}

/**
 * Shows a theme: the system's, or the one chosen (site.css, data-theme).
 * @param {string} theme
 */
function applyTheme(theme) {
  if (theme === 'system') {
    delete document.documentElement.dataset.theme;
  } else {
    document.documentElement.dataset.theme = theme;
  }
}

/**
 * Keeps a choice; `system` is the absence of one.
 * @param {string} theme
 */
function keepTheme(theme) {
  try {
    if (theme === 'system') {
      localStorage.removeItem(THEME_KEY);
    } else {
      localStorage.setItem(THEME_KEY, theme);
    }
  } catch (error) {
    // Storage is off: the choice holds for this page only.
  }
}

/**
 * Shows the theme button of the header, which is hidden without a script.
 * Its labels are in its data attributes, one per theme.
 */
function startThemeButton() {
  const button = document.querySelector('button.theme');
  if (!button) return;
  const show = (theme) => {
    button.dataset.current = theme;
    button.textContent = button.dataset[theme];
  };
  show(chosenTheme());
  button.hidden = false;
  button.addEventListener('click', () => {
    const theme = nextTheme(button.dataset.current);
    keepTheme(theme);
    applyTheme(theme);
    show(theme);
  });
}

/**
 * Lets the key `/` put the cursor in the search box, from anywhere on the
 * page but a field, and shows the hint in the box.
 */
function startSlash() {
  const box = document.querySelector('.search input');
  const hint = document.querySelector('.search .slash');
  if (!box) return;
  if (hint) hint.hidden = false;
  document.addEventListener('keydown', (event) => {
    if (event.key !== '/' || event.ctrlKey || event.metaKey || event.altKey) {
      return;
    }
    if (event.target.closest('input, textarea, select, [contenteditable]')) {
      return;
    }
    event.preventDefault();
    box.focus();
  });
}

/**
 * Folds a text as loopgt/website/text.py does.
 * @param {string} text
 * @return {string} Lower-case words without accents and punctuation.
 */
function normalise(text) {
  return text.normalize('NFKD')
      .replace(/\p{M}/gu, '')
      .toLowerCase()
      .replace(/[^\p{L}\p{N}]+/gu, ' ')
      .trim();
}

/**
 * Splits a query into its words.
 * @param {string} query
 * @return {!Array<string>}
 */
function tokens(query) {
  return normalise(query).split(' ').filter(Boolean);
}

/**
 * Whether some word starts with a token.
 * @param {string} words Folded words.
 * @param {string} token
 * @return {boolean}
 */
function has(words, token) {
  return ` ${words}`.includes(` ${token}`);
}

/**
 * Searches the index. Every token of the query must match.
 * @param {!Object} index The index, as search_index.py writes it.
 * @param {string} query
 * @return {!Object} The papers whose own record matches (`own`), those that
 *     match together with what they are linked to (`linked`, with the links),
 *     the results and the open questions.
 */
function search(index, query) {
  const wanted = tokens(query);
  const found = {own: [], linked: [], results: [], questions: []};
  if (!wanted.length) return found;
  const all = (words) => wanted.every((token) => has(words, token));
  for (const paper of index.papers) {
    const own = Object.values(paper.own).join(' ');
    if (all(own)) {
      const fields = Object.keys(paper.own).filter(
          (name) => wanted.some((token) => has(paper.own[name], token)));
      found.own.push({paper, fields});
      continue;
    }
    const links = paper.links.filter((link) => all(`${own} ${link.words}`));
    if (links.length) found.linked.push({paper, links});
  }
  found.results = index.results.filter((result) => all(result.words));
  found.questions = index.questions.filter((question) => all(question.words));
  return found;
}

// How many items of each kind the panel shows.
const PANEL_LIMITS = {papers: 5, results: 3, questions: 3};

/**
 * Says what the panel under the search box shows for a query.
 * @param {!Object} index The index, as search_index.py writes it.
 * @param {string} query
 * @return {!Object} `groups`, each with its `kind`, how many items match
 *     (`count`) and the first ones (`items`, each with `title`, `url` relative
 *     to the root of the site and `note`), and how many match in all
 *     (`total`).
 */
function panelGroups(index, query) {
  const found = search(index, query);
  const words = index.wording;
  const papers = [
    ...found.own.map(({paper}) => ({
      title: paper.title, url: paper.url, note: paper.by})),
    ...found.linked.map(({paper, links}) => ({
      title: paper.title,
      url: paper.url,
      note: words.through + (index.names[links[0].id] || [links[0].id])[0],
    })),
  ];
  const results = found.results.map((result) => ({
    title: result.title,
    url: result.url,
    note: `${result.grade[1]} · ${result.date}`,
  }));
  const questions = found.questions.map((question) => ({
    title: question.title, url: question.url, note: question.where}));
  const groups = [
    ['papers', papers], ['results', results], ['questions', questions],
  ].filter(([, items]) => items.length).map(([kind, items]) => ({
    kind, count: items.length, items: items.slice(0, PANEL_LIMITS[kind])}));
  return {
    groups,
    total: papers.length + results.length + questions.length,
  };
}

/**
 * Moves the active item of a list by a key.
 * @param {number} active The active item, or -1 if there is none.
 * @param {number} count How many items there are.
 * @param {string} key `ArrowDown` or `ArrowUp`.
 * @return {number} The item that is active after the key; it wraps around.
 */
function step(active, count, key) {
  if (!count) return -1;
  if (key === 'ArrowDown') return active + 1 >= count ? 0 : active + 1;
  return active <= 0 ? count - 1 : active - 1;
}

/**
 * Builds an element. Text becomes text, never markup.
 * @param {string} name
 * @param {!Object<string, string>} attributes
 * @param {...(Node|string)} children
 * @return {!Element}
 */
function el(name, attributes, ...children) {
  const element = document.createElement(name);
  for (const [key, value] of Object.entries(attributes)) {
    element.setAttribute(key, value);
  }
  element.append(...children.filter((child) => child !== ''));
  return element;
}

/** @return {!Element} */
function badge(text, colour) {
  return el('span', {class: `badge ${colour}`}, text);
}

/**
 * Returns a text with the words that match marked.
 * @param {string} text
 * @param {!Array<string>} wanted
 * @return {!Array<Node|string>}
 */
function marked(text, wanted) {
  return text.split(/([\p{L}\p{N}\p{M}]+)/u).map((part, number) => {
    const word = number % 2 ? normalise(part) : '';
    const hit = word && wanted.some((token) => word.startsWith(token));
    return hit ? el('mark', {}, part) : part;
  });
}

/** Joins texts as "a", "a and b" or "a, b and c". */
function listing(items) {
  if (items.length < 2) return items.join('');
  return `${items.slice(0, -1).join(', ')} and ${items[items.length - 1]}`;
}

/** Fills the places in braces of a fixed sentence. */
function fill(sentence, values) {
  return sentence.replace(/\{(\w+)\}/g, (_, name) => values[name]);
}

/** Shows what a search found. */
class Findings {
  constructor(index, query, container) {
    this.index = index;
    this.words = index.wording;
    this.query = query;
    this.wanted = tokens(query);
    this.container = container;
    this.found = search(index, query);
  }

  count(kind, number) {
    return `${number} ${this.words.nouns[kind][number === 1 ? 0 : 1]}`;
  }

  heading() {
    const numbers = {
      papers: this.found.own.length + this.found.linked.length,
      results: this.found.results.length,
      questions: this.found.questions.length,
    };
    const counts = Object.entries(numbers)
                       .filter(([, number]) => number)
                       .map(([kind, number]) => this.count(kind, number));
    const total = Object.values(numbers).reduce((sum, n) => sum + n, 0);
    const sentence = !total ? this.words.none :
                              this.words.match[total === 1 ? 0 : 1];
    const title = fill(sentence, {
      counts: listing(counts),
      query: this.query,
    });
    return {numbers, total, title: el('h1', {}, title)};
  }

  pills(numbers, total) {
    const kinds = [['', this.words.all, total]];
    for (const kind of ['papers', 'results', 'questions']) {
      if (numbers[kind]) kinds.push([kind, this.words[kind], numbers[kind]]);
    }
    const buttons = kinds.map(([kind, words, number]) => el('button', {
      'type': 'button',
      'class': 'pill',
      'aria-pressed': kind ? 'false' : 'true',
      'data-kind': kind,
    }, `${words} ${number}`));
    for (const button of buttons) {
      button.addEventListener('click', () => {
        for (const other of buttons) {
          other.setAttribute('aria-pressed', String(other === button));
        }
        for (const part of this.container.querySelectorAll('[data-part]')) {
          const kind = button.dataset.kind;
          part.hidden = Boolean(kind) && part.dataset.part !== kind;
        }
      });
    }
    return el('div', {class: 'pills'}, ...buttons);
  }

  part(kind, title, number, ...children) {
    return el(
        'section', {'class': 'found', 'data-part': kind},
        el('h2', {}, `${title}: ${number}`), ...children);
  }

  title(item) {
    return el(
        'a', {class: 'title', href: item.url},
        ...marked(item.title, this.wanted));
  }

  byline(paper) {
    return el('p', {class: 'byline'}, ...marked(paper.by, this.wanted));
  }

  ownPaper({paper, fields}) {
    const facts = paper.facts.map(
        ([colour, name, words]) =>
            el('li', {}, badge(name, colour), ' ', words));
    if (paper.read) facts.push(el('li', {}, badge(paper.read, 'amber')));
    const where = listing(fields.map((name) => this.words.fields[name]));
    let note = fill(this.words.matched, {fields: where});
    if (paper.cited) {
      note += ` ${fill(this.words.cited, {number: paper.cited})}`;
    }
    return el(
        'article', {}, this.byline(paper), this.title(paper),
        el('ul', {class: 'plain'}, ...facts), el('p', {class: 'note'}, note));
  }

  link(id) {
    const [title, url] = this.index.names[id];
    return el('a', {href: url}, ...marked(title, this.wanted));
  }

  linkedPaper({paper, links}) {
    const [first, ...others] = links;
    const line = el('p', {class: 'note'});
    line.append(
        first.kind === 'model' ? this.words.inModel :
                                 `${this.words.inResult}${first.in}`);
    if (first.read) line.append(' ', badge(first.read, 'amber'));
    const also = others.flatMap(
        (other, number) => [number ? ', ' : '', this.link(other.id)]);
    return el(
        'article', {}, this.byline(paper), this.title(paper), line,
        also.length ? el('p', {class: 'note'}, this.words.also, ...also) : '');
  }

  /** The papers matched through a link, grouped by the first link. */
  linkedPapers() {
    const groups = new Map();
    for (const item of this.found.linked) {
      const {id, kind} = item.links[0];
      if (!groups.has(id)) groups.set(id, {kind, items: []});
      groups.get(id).items.push(item);
    }
    return [...groups].flatMap(([id, {kind, items}]) => [
      el('p', {class: 'note'},
         kind === 'model' ? this.words.linkedModel : this.words.linkedResult,
         this.link(id), '.'),
      ...items.map((item) => this.linkedPaper(item)),
    ]);
  }

  result(result) {
    return el(
        'article', {},
        el('div', {class: 'row'}, this.title(result),
           el('span', {class: 'aside'},
              badge(result.grade[1], result.grade[0]), ' ',
              badge(result.trust, 'green'), ' ',
              el('time', {class: 'date'}, result.date))),
        el('p', {}, ...marked(result.claim, this.wanted)));
  }

  question(question) {
    return el(
        'article', {}, this.title(question),
        el('p', {class: 'note'}, question.where),
        el('p', {}, ...marked(question.text, this.wanted)));
  }

  show() {
    const {numbers, total, title} = this.heading();
    const parts = [
      title,
      el('p', {class: 'note'}, this.container.dataset.note),
    ];
    const {own, linked, results, questions} = this.found;
    if (total) parts.push(this.pills(numbers, total));
    if (own.length) {
      parts.push(this.part('papers', this.words.own, own.length,
                           ...own.map((item) => this.ownPaper(item))));
    }
    if (linked.length) {
      parts.push(this.part('papers', this.words.linked, linked.length,
                           ...this.linkedPapers()));
    }
    if (results.length) {
      parts.push(this.part('results', this.words.results, results.length,
                           ...results.map((item) => this.result(item))));
    }
    if (questions.length) {
      parts.push(this.part('questions', this.words.questions, questions.length,
                           ...questions.map((item) => this.question(item))));
    }
    this.container.replaceChildren(...parts);
  }
}

/** Shows the cards with a tag, or all of them. */
function filter(listed, show) {
  for (const button of listed.querySelectorAll('[data-show]')) {
    button.setAttribute('aria-pressed', String(button.dataset.show === show));
  }
  for (const card of listed.querySelectorAll('[data-tags]')) {
    const tags = card.dataset.tags.split(' ');
    card.hidden = Boolean(show) && !tags.includes(show);
  }
  // A group with nothing left to show goes with it.
  for (const group of listed.querySelectorAll('[data-group]')) {
    group.hidden = !group.querySelector('[data-tags]:not([hidden])');
  }
}

/**
 * Starts the filters of a list other than the papers' (`data-filtered`):
 * the questions, by where they stand. `?show=` chooses one at once.
 */
function startFilters() {
  const show = new URLSearchParams(location.search).get('show') || '';
  for (const listed of document.querySelectorAll('[data-filtered]')) {
    for (const button of listed.querySelectorAll('[data-show]')) {
      button.addEventListener('click', () => filter(listed, button.dataset.show));
    }
    filter(listed, show);
  }
}

/** The index, fetched at most once for the page. */
const indexes = new Map();

/**
 * Returns the index, which is fetched the first time that it is asked for.
 * @param {string} url
 * @return {!Promise<!Object>}
 */
function loadIndex(url) {
  if (!indexes.has(url)) {
    indexes.set(url, fetch(url).then((response) => {
      if (!response.ok) throw new Error(String(response.status));
      return response.json();
    }));
  }
  return indexes.get(url);
}

/** The panel under a search box, which searches as the reader types. */
class Panel {
  constructor(form) {
    this.form = form;
    this.input = form.querySelector('input[role="combobox"]');
    this.panel = form.querySelector('[role="listbox"]');
    this.root = this.panel.dataset.root;
    this.options = [];
    this.active = -1;
    this.input.addEventListener('input', () => this.update());
    this.input.addEventListener('focus', () => {
      if (this.input.value.trim() && this.index) this.update();
    });
    this.input.addEventListener('keydown', (event) => this.key(event));
    form.addEventListener('focusout', (event) => {
      if (!form.contains(event.relatedTarget)) this.close();
    });
  }

  /** Searches for what the box holds now. */
  async update() {
    const query = this.input.value;
    if (!tokens(query).length) {
      this.close();
      return;
    }
    if (!this.index) this.show([el('p', {}, this.panel.dataset.searching)]);
    try {
      this.index = await loadIndex(this.panel.dataset.index);
    } catch (error) {
      this.show([el('p', {}, this.panel.dataset.failed)]);
      return;
    }
    // A later keystroke has its own search.
    if (this.input.value === query) this.render(query);
  }

  render(query) {
    const {groups, total} = panelGroups(this.index, query);
    const words = this.index.wording;
    const wanted = tokens(query);
    const parts = [];
    this.options = [];
    for (const {kind, count, items} of groups) {
      parts.push(el('p', {class: 'group'}, `${words[kind]}: ${count}`));
      for (const item of items) {
        parts.push(this.option(this.root + item.url,
                               marked(item.title, wanted),
                               marked(item.note, wanted)));
      }
    }
    const all = `${this.form.getAttribute('action')}?q=` +
        encodeURIComponent(query.trim());
    if (total) {
      parts.push(this.option(all, [fill(words.allFound, {query})], []));
    } else {
      parts.push(el('p', {}, fill(words.none, {query})));
    }
    this.show(parts);
  }

  option(url, title, note) {
    const option = el(
        'a', {
          'role': 'option',
          'id': `${this.panel.id}-${this.options.length}`,
          'href': url,
          'aria-selected': 'false',
          'tabindex': '-1',
        },
        el('span', {class: 'title'}, ...title),
        note.length ? el('span', {class: 'note'}, ...note) : '');
    this.options.push(option);
    return option;
  }

  show(parts) {
    this.panel.replaceChildren(...parts);
    this.panel.hidden = false;
    this.input.setAttribute('aria-expanded', 'true');
    this.select(-1);
  }

  close() {
    this.panel.hidden = true;
    this.input.setAttribute('aria-expanded', 'false');
    this.select(-1);
  }

  select(active) {
    this.active = active;
    this.options.forEach((option, number) => {
      option.setAttribute('aria-selected', String(number === active));
    });
    if (active >= 0) {
      this.input.setAttribute('aria-activedescendant', this.options[active].id);
      this.options[active].scrollIntoView({block: 'nearest'});
    } else {
      this.input.removeAttribute('aria-activedescendant');
    }
  }

  key(event) {
    const open = !this.panel.hidden;
    if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
      if (!open) return;
      event.preventDefault();
      this.select(step(this.active, this.options.length, event.key));
    } else if (event.key === 'Enter' && open && this.active >= 0) {
      // Otherwise Enter sends the form, to the list of papers.
      event.preventDefault();
      location.href = this.options[this.active].href;
    } else if (event.key === 'Escape' && open) {
      event.preventDefault();
      this.close();
    }
  }
}

/**
 * Shows the buttons that copy a line into the clipboard (layout.copy_box).
 * Where the browser cannot copy, the button selects the line instead.
 */
function startCopyButtons() {
  for (const button of document.querySelectorAll('button.copy')) {
    const line = button.parentElement.querySelector('code');
    if (!line) continue;
    const label = button.textContent;
    button.hidden = false;
    button.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(line.textContent);
        button.textContent = button.dataset.copied;
      } catch (error) {
        const range = document.createRange();
        range.selectNodeContents(line);
        const selection = window.getSelection();
        selection.removeAllRanges();
        selection.addRange(range);
        button.textContent = button.dataset.selected;
      }
      setTimeout(() => {
        button.textContent = label;
      }, 2000);
    });
  }
}

/**
 * Says on which side a row that scrolls sideways has more past its edge.
 * @param {number} left How far it is scrolled.
 * @param {number} shown How wide it shows.
 * @param {number} whole How wide its content is.
 * @return {{left: boolean, right: boolean}}
 */
function edges(left, shown, whole) {
  return {left: left > 1, right: left + shown < whole - 1};
}

/**
 * Returns how far to scroll a row so that an item in it shows: as it is if
 * the item shows whole, else with the item in the middle, as far as the row
 * can scroll.
 * @param {number} left How far the row is scrolled.
 * @param {number} start Where the item starts in the row's content.
 * @param {number} width How wide the item is.
 * @param {number} shown How wide the row shows.
 * @param {number} whole How wide its content is.
 * @return {number}
 */
function centred(left, start, width, shown, whole) {
  if (start >= left && start + width <= left + shown) return left;
  const wanted = start - (shown - width) / 2;
  return Math.max(0, Math.min(wanted, whole - shown));
}

/**
 * Where the sections of the header do not fit and scroll sideways, as on a
 * phone, shows the current one and fades the edge that has more past it.
 */
function startSections() {
  for (const nav of document.querySelectorAll('nav.sections')) {
    const mark = () => {
      const more = edges(nav.scrollLeft, nav.clientWidth, nav.scrollWidth);
      nav.classList.toggle('more-left', more.left);
      nav.classList.toggle('more-right', more.right);
    };
    const current = nav.querySelector('[aria-current]');
    if (current && nav.clientWidth && nav.scrollWidth > nav.clientWidth) {
      const start = current.getBoundingClientRect().left -
          nav.getBoundingClientRect().left + nav.scrollLeft;
      nav.scrollLeft = centred(nav.scrollLeft, start, current.offsetWidth,
                               nav.clientWidth, nav.scrollWidth);
    }
    mark();
    nav.addEventListener('scroll', mark, {passive: true});
    window.addEventListener('resize', mark);
  }
}

/** Runs the search and the filters of the page that has them. */
async function start() {
  const query = new URLSearchParams(location.search);
  const wanted = (query.get('q') || '').trim();
  for (const form of document.querySelectorAll('form.search')) {
    new Panel(form);
  }
  const listed = document.getElementById('listed');
  const container = document.getElementById('found');
  if (!listed || !container) return;
  const input = document.querySelector('form.search input');
  if (input) input.value = wanted;
  for (const button of listed.querySelectorAll('[data-show]')) {
    button.addEventListener('click', () => filter(listed, button.dataset.show));
  }
  filter(listed, query.get('show') || '');
  if (!tokens(wanted).length) return;
  container.hidden = false;
  try {
    new Findings(await loadIndex(container.dataset.index), wanted, container)
        .show();
    listed.hidden = true;
  } catch (error) {
    container.replaceChildren(
        el('p', {class: 'note'}, container.dataset.failed));
  }
}

if (typeof document === 'undefined') {
  module.exports = {
    normalise, tokens, search, panelGroups, step, nextTheme, edges, centred,
  };
} else {
  applyTheme(chosenTheme());
  const ready = () => {
    startThemeButton();
    startSlash();
    startFilters();
    startCopyButtons();
    startSections();
    start();
  };
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', ready);
  } else {
    ready();
  }
}
