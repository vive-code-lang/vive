(() => {
  'use strict';
  const script = document.currentScript || document.querySelector('script[data-base]');
  const base = script?.dataset.base || '';
  const root = document.documentElement;
  const themeButton = document.querySelector('.theme-toggle');
  let stored = null;
  try {
    stored = localStorage.getItem('vive-theme');
    if (stored === 'light' || stored === 'dark') localStorage.setItem('vive-theme', stored);
  } catch {}
  const media = matchMedia('(prefers-color-scheme: dark)');
  function setTheme(value) {
    root.dataset.theme = value;
    document.querySelectorAll('meta[name="theme-color"]').forEach(meta => { meta.content=getComputedStyle(root).getPropertyValue('--canvas').trim(); });
    if (themeButton) {
      themeButton.textContent = value === 'dark' ? 'Light' : 'Dark';
      themeButton.setAttribute('aria-label', `Switch to ${value === 'dark' ? 'light' : 'dark'} theme`);
    }
  }
  setTheme(stored === 'dark' || stored === 'light' ? stored : media.matches ? 'dark' : 'light');
  media.addEventListener('change', event => { if (!stored) setTheme(event.matches ? 'dark' : 'light'); });
  themeButton?.addEventListener('click', () => {
    stored = root.dataset.theme === 'dark' ? 'light' : 'dark';
    setTheme(stored);
    try { localStorage.setItem('vive-theme', stored); } catch {}
  });
  const menu = document.querySelector('.menu-toggle');
  const navigation = document.querySelector('#navigation');
  menu?.addEventListener('click', () => {
    const open = menu.getAttribute('aria-expanded') !== 'true';
    menu.setAttribute('aria-expanded', String(open)); navigation.classList.toggle('open', open);
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
      if (menu) { menu.setAttribute('aria-expanded', 'false'); navigation.classList.remove('open'); }
      if (results.contains(document.activeElement)) search.focus();
      closeSearch();
    }
    if (event.key === '/' && !['INPUT','TEXTAREA'].includes(document.activeElement.tagName)) {
      event.preventDefault(); document.querySelector('#search').focus();
    }
  });
  const search = document.querySelector('#search');
  const results = document.querySelector('#search-results');
  let indexPromise, searchVersion = 0;
  function closeSearch() { results.hidden = true; search.setAttribute('aria-expanded', 'false'); }
  function message(text) { const p = document.createElement('p'); p.textContent = text; results.replaceChildren(p); }
  async function loadIndex() {
    const response = await fetch(base + 'assets/search.json');
    if (!response.ok) throw new Error('Search index unavailable');
    const rows = await response.json();
    return rows.map(row => ({
      ...row,
      name: row.title.toLowerCase(),
      terms: (row.title + ' ' + row.url.split('/').pop().replace(/\.html$/, '')).toLowerCase(),
      body: row.text.toLowerCase(),
      headings: row.headings.map(([id, label]) => ({id, label, name: label.toLowerCase()})),
    }));
  }
  function findPages(index, query, words) {
    const matchesTopic = text => words.every(word => text.includes(word));
    const fragment = query.replace(/^#/, '');
    const matches = [];
    for (const row of index) {
      const anchor = row.anchors.find(id => id.toLowerCase() === fragment);
      if (!anchor && !words.every(word => row.terms.includes(word) || row.body.includes(word))) continue;
      const titleHits = words.filter(word => row.name.includes(word)).length;
      const titleMatch = matchesTopic(row.terms);
      const heading = titleMatch ? null : row.headings.find(section => matchesTopic(section.name));
      matches.push({row, titleHits, anchor, heading, topic: titleMatch || Boolean(heading)});
    }
    matches.sort((a, b) =>
      Number(b.anchor !== undefined) - Number(a.anchor !== undefined) ||
      Number(b.row.name === query) - Number(a.row.name === query) ||
      Number(b.topic) - Number(a.topic) ||
      Number(b.row.primary) - Number(a.row.primary) ||
      b.titleHits - a.titleHits ||
      Number(b.row.maintained) - Number(a.row.maintained) ||
      Number(b.row.name.includes(query)) - Number(a.row.name.includes(query))
    );
    return matches.slice(0, 10);
  }
  search?.addEventListener('input', async () => {
    const version = ++searchVersion;
    const query = search.value.trim().toLowerCase();
    if (query.length < 2) { closeSearch(); return; }
    results.hidden = false; search.setAttribute('aria-expanded', 'true'); message('Searching documentation…');
    try {
      indexPromise ||= loadIndex();
      const index = await indexPromise;
      if (version !== searchVersion) return;
      const words = query.split(/\s+/);
      const found = findPages(index, query, words);
      if (!found.length) { message('No matching pages. Try a command, language rule or study title.'); return; }
      results.replaceChildren();
      for (const {row, anchor, heading} of found) {
        const a = document.createElement('a'); a.href = base + row.url;
        if (anchor || heading) a.hash = anchor || heading.id;
        const kind = document.createElement('b'); kind.className = 'result-kind'; kind.textContent = row.kind;
        const strong = document.createElement('strong'); strong.textContent = row.title;
        const small = document.createElement('small');
        const at = row.body.indexOf(anchor?.toLowerCase() || query);
        const match = at < 0 ? row.body.indexOf(words[0]) : at;
        const start = Math.max(0, match - (anchor ? 0 : 45));
        small.append(kind, ' · ', heading?.label || row.text.slice(start, start + 160));
        a.append(strong, small); results.append(a);
      }
    } catch {
      if (version === searchVersion) message('Search could not load. Browse the documentation navigation or reload the local server.');
      indexPromise = null;
    }
  });
  search?.addEventListener('keydown', event => {
    if ((event.key === 'ArrowDown' || event.key === 'Enter') && !results.hidden) {
      event.preventDefault(); results.querySelector('a')?.focus();
    }
  });
  document.addEventListener('click', event => { if (!event.target.closest('search')) closeSearch(); });
  const notice = document.querySelector('#notice');
  let noticeTimer;
  document.querySelectorAll('[data-copy]').forEach(button => button.addEventListener('click', async () => {
    try { await navigator.clipboard.writeText(button.dataset.copy); notice.textContent = 'Command copied'; }
    catch { notice.textContent = 'Copy unavailable. Select the command text to copy it.'; }
    clearTimeout(noticeTimer); noticeTimer = setTimeout(() => { notice.textContent = ''; }, 3000);
  }));
  let kernelPromise;
  const run = document.querySelector('#run-kernel');
  run?.addEventListener('click', async () => {
    const input = document.querySelector('#kernel-input');
    const label = document.querySelector('#kernel-label');
    const output = document.querySelector('#kernel-output');
    const n = Number(input.value);
    if (!input.value || !Number.isInteger(n) || n < 0 || n > 10000) {
      label.textContent = 'Enter a whole number from 0 to 10,000.'; output.textContent = 'Invalid'; input.focus(); return;
    }
    run.disabled = true; label.textContent = 'Loading the local Wasm artifact...';
    try {
      kernelPromise ||= fetch(base + 'assets/kernel.wasm').then(response => {
        if (!response.ok) throw new Error('Artifact unavailable'); return response.arrayBuffer();
      }).then(bytes => WebAssembly.instantiate(bytes));
      const { instance } = await kernelPromise;
      output.textContent = String(instance.exports.bl_fn_kernel(BigInt(n)));
      label.textContent = 'Executed locally in WebAssembly.';
      const container = output.closest('.kernel-result'); container.classList.remove('executed');
      requestAnimationFrame(() => container.classList.add('executed'));
    } catch {
      label.textContent = 'Artifact could not run. Rebuild with ./vive docs.'; output.textContent = 'Unavailable'; kernelPromise = null;
    } finally { run.disabled = false; }
  });
})();
