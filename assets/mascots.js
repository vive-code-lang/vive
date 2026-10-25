(() => {
  'use strict';
  const data = JSON.parse(document.getElementById('concept-data').textContent);
  const root = document.documentElement;
  const base = '../../assets/mascots/round-01/originals/';
  const find = id => data.find(c => c.id === id);
  const validIds = new Set(data.map(c => c.id));
  let active = data[0], filter = 'all', favorites = new Set(), dark = matchMedia('(prefers-color-scheme: dark)').matches;
  try {
    const saved = JSON.parse(localStorage.getItem('vive-mascot-shortlist-v1') || '[]');
    if (Array.isArray(saved)) favorites = new Set(saved.filter(id => validIds.has(id)));
    const storedTheme = localStorage.getItem('vive-mascot-theme');
    if (storedTheme === 'dark' || storedTheme === 'light') dark = storedTheme === 'dark';
  } catch {}
  function theme() {
    root.dataset.studioTheme = dark ? 'dark' : 'light';
    const button = document.getElementById('studio-theme');
    button.textContent = dark ? 'Light' : 'Dark';
    button.setAttribute('aria-label', `Switch to ${dark ? 'light' : 'dark'} theme`);
  }
  function select(id, scroll = false) {
    const c = find(id); if (!c) return;
    active = c;
    for (const [key, value] of Object.entries({ink: c.ink, paper: c.paper, main: c.primary, accent: c.accent, night: c.dark})) root.style.setProperty(`--concept-${key}`, value);
    const art = document.getElementById('active-image');
    art.src = base + c.id + '.png'; art.alt = `${c.name} the ${c.species.toLowerCase()}, wearing dark glasses`;
    document.getElementById('active-number').textContent = String(c.number).padStart(2, '0') + ' / ' + c.species;
    document.getElementById('active-palette').textContent = c.palette;
    document.getElementById('active-name').textContent = c.name;
    document.getElementById('active-tagline').textContent = c.tagline;
    document.getElementById('active-reason').textContent = c.reason;
    document.getElementById('application-palette').textContent = c.palette;
    const application = document.getElementById('application-image'); application.src = art.src; application.alt = c.name + ' mascot preview';
    document.querySelector('link[rel=icon]').href = art.src;
    document.querySelectorAll('[data-preview]').forEach(button => button.setAttribute('aria-pressed', String(button.dataset.preview === c.id)));
    if (scroll) document.getElementById('live-preview').scrollIntoView({behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth'});
  }
  function updateFavorites() {
    document.querySelectorAll('[data-favorite]').forEach(button => {
      const selected = favorites.has(button.dataset.favorite);
      button.setAttribute('aria-pressed', String(selected));
      button.setAttribute('aria-label', `${selected ? 'Remove' : 'Shortlist'} ${find(button.dataset.favorite).name}${selected ? ' from shortlist' : ''}`);
    });
    document.getElementById('shortlist-count').textContent = favorites.size;
    const names = data.filter(c => favorites.has(c.id)).map(c => `${String(c.number).padStart(2, '0')} / ${c.name}`);
    document.getElementById('selection-summary').textContent = names.length ? 'Your shortlist: ' + names.join(', ') + '.' : 'No favorites saved yet.';
    try {localStorage.setItem('vive-mascot-shortlist-v1', JSON.stringify([...favorites]));} catch {}
    applyFilter();
  }
  function applyFilter() {
    let visible = 0;
    document.querySelectorAll('.concept').forEach(card => {
      const show = filter === 'all' || card.dataset.kind === filter || (filter === 'shortlist' && favorites.has(card.dataset.id));
      card.hidden = !show; if (show) visible++;
    });
    document.querySelectorAll('[data-filter]').forEach(button => button.setAttribute('aria-pressed', String(button.dataset.filter === filter)));
    document.getElementById('shown-count').textContent = visible + (visible === 1 ? ' direction' : ' directions');
    document.getElementById('empty-shortlist').hidden = filter !== 'shortlist' || visible > 0;
  }
  function compare(side, id) {
    const c = find(id); if (!c) return;
    const slot = document.getElementById('compare-' + side);
    slot.style.setProperty('--paper', c.paper); slot.style.setProperty('--ink', c.ink);
    const image = slot.querySelector('img'); image.src = base + c.id + '.png'; image.alt = c.name + ', ' + c.species + ', in dark glasses';
    slot.querySelector('h3').textContent = c.name + ' / ' + c.species;
    slot.querySelector('p').textContent = c.reason;
    document.getElementById('select-' + side).value = id;
  }
  document.querySelectorAll('[data-preview]').forEach(button => button.addEventListener('click', () => select(button.dataset.preview, true)));
  document.querySelectorAll('[data-favorite]').forEach(button => button.addEventListener('click', () => {const id = button.dataset.favorite; favorites.has(id) ? favorites.delete(id) : favorites.add(id); updateFavorites();}));
  document.querySelectorAll('[data-filter]').forEach(button => button.addEventListener('click', () => {filter = button.dataset.filter; applyFilter();}));
  document.getElementById('studio-theme').addEventListener('click', () => {dark = !dark; theme(); try {localStorage.setItem('vive-mascot-theme', dark ? 'dark' : 'light');} catch {}});
  for (const [id, direction] of [['previous', -1], ['next', 1]]) document.getElementById(id).addEventListener('click', () => select(data[(data.indexOf(active) + direction + data.length) % data.length].id));
  document.getElementById('replay').addEventListener('click', async () => {
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) return;
    const img = document.getElementById('active-image'); img.classList.remove('swing');
    await new Promise(requestAnimationFrame); await new Promise(requestAnimationFrame); img.classList.add('swing');
  });
  for (const side of ['left', 'right']) document.getElementById('select-' + side).addEventListener('change', event => compare(side, event.target.value));
  document.getElementById('copy-shortlist').addEventListener('click', async () => {
    const selected = data.filter(c => favorites.has(c.id));
    const text = selected.length ? 'My Vive mascot shortlist: ' + selected.map(c => `${c.number}. ${c.name} (${c.species}; ${c.palette})`).join(', ') + '.' : `My Vive mascot pick: ${active.number}. ${active.name} (${active.species}; ${active.palette}).`;
    try {await navigator.clipboard.writeText(text); document.getElementById('copy-status').textContent = 'Copied. Paste it into our conversation.';}
    catch {document.getElementById('copy-status').textContent = text;}
  });
  theme(); select(data[0].id); updateFavorites(); compare('left', '01-nori'); compare('right', '13-jive');
})();
