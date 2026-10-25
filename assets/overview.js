(() => {
  'use strict';
  const snapshot = document.querySelector('#overview-data');
  if (!snapshot) return;
  const data = JSON.parse(snapshot.textContent);
  const format = value => value.toLocaleString('en-US');
  const byId = id => document.getElementById(id);

  document.querySelectorAll('[data-profile]').forEach(button => {
    button.addEventListener('click', () => {
      const profile = button.dataset.profile;
      const result = data.profiles[profile];
      document.querySelectorAll('[data-profile]').forEach(item => item.setAttribute('aria-pressed', String(item === button)));
      const reduction = (100 * (1 - result.bytes / result.baselineBytes)).toFixed(1);
      byId('artifact-value').textContent = format(result.bytes);
      byId('artifact-reduction').textContent = reduction + '%';
      byId('candidate-bytes').textContent = format(result.bytes) + ' B';
      byId('candidate-bar').style.setProperty('--bar-scale', result.bytes / result.baselineBytes);
      byId('artifact-hash').textContent = result.hash;
      byId('warm-timing').textContent = format(result.ns) + ' ns/call';
      byId('profile-announcement').textContent = `${profile === 'size' ? 'Size' : 'Speed'} profile: ${format(result.bytes)} bytes, ${reduction}% smaller than the earlier kernel. Tuned Rust control: ${format(result.rustBytes)} bytes.`;
    });
  });

  document.querySelectorAll('[data-layout]').forEach(button => {
    button.addEventListener('click', () => {
      const row = data.layouts.find(item => item.count === Number(button.dataset.layout));
      document.querySelectorAll('[data-layout]').forEach(item => item.setAttribute('aria-pressed', String(item === button)));
      for (const name of ['shared', 'hybrid', 'specialized']) {
        const output = byId(name + '-bytes');
        output.replaceChildren(document.createTextNode(format(row[name])));
        const unit = document.createElement('small'); unit.textContent = ' B'; output.append(unit);
        const circle = document.querySelector(`[data-dot="${name}"]`);
        circle.setAttribute('cx', 64 + (row.count - 1) / 63 * 592);
        circle.setAttribute('cy', 292 - row[name] / 10240 * 240);
      }
      const x = 64 + (row.count - 1) / 63 * 592;
      byId('plot-cursor').setAttribute('x1', x); byId('plot-cursor').setAttribute('x2', x);
      byId('rust-shared-bytes').textContent = format(row.rustShared) + ' B';
      byId('growth-description').textContent = `At ${row.count} layouts, shared code is ${format(row.shared)} bytes, the hybrid is ${format(row.hybrid)} bytes, fully specialized proven Rust is ${format(row.specialized)} bytes, and shared proven Rust is ${format(row.rustShared)} bytes.`;
    });
  });

  const search = byId('language-search');
  const status = byId('language-status');
  const show = byId('show-languages');
  const entries = [...document.querySelectorAll('.language-entry')];
  let expanded = false;
  function filterLanguages() {
    const query = search.value.trim().toLowerCase();
    const filtering = query.length > 0 || status.value !== 'all';
    const matches = entries.filter(entry => entry.dataset.name.includes(query) &&
      (status.value === 'all' || (status.value === 'gaps' ? entry.dataset.gap === 'true' : entry.dataset.gap === 'false')));
    const displayed = new Set(filtering || expanded ? matches : matches.slice(0, 12));
    entries.forEach(entry => { entry.hidden = !displayed.has(entry); });
    byId('language-count').textContent = filtering ? `${matches.length} ${matches.length === 1 ? 'dossier' : 'dossiers'} match` : `${displayed.size} of ${entries.length} dossiers`;
    byId('language-empty').hidden = matches.length !== 0;
    show.hidden = filtering;
    show.firstChild.textContent = expanded ? 'Show featured dossiers ' : `Show all ${entries.length} dossiers `;
    show.setAttribute('aria-expanded', String(expanded));
  }
  show.setAttribute('aria-controls', 'language-grid');
  show.addEventListener('click', () => { expanded = !expanded; filterLanguages(); });
  search.addEventListener('input', filterLanguages);
  status.addEventListener('change', filterLanguages);
  filterLanguages();
})();
