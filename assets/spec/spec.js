/* Local reference-reader controls. Content and links work without JavaScript. */
(() => {
  'use strict';
  const root = document.documentElement;
  const status = document.querySelector('#reader-status');
  const theme = document.querySelector('#theme-toggle');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const currentTheme = () => root.dataset.theme || (dark.matches ? 'dark' : 'light');
  const say = text => { status.textContent = text; };
  function applyTheme(value, persist = true) {
    root.dataset.theme = value;
    theme.textContent = value === 'dark' ? 'Light' : 'Dark';
    theme.setAttribute('aria-label', `Use ${value === 'dark' ? 'light' : 'dark'} theme`);
    if (persist) { try { localStorage.setItem('vive-theme', value); } catch (_) {} }
    document.querySelectorAll('[data-motion]').forEach(figure => {
      const button = figure.querySelector('button');
      button.setAttribute('aria-pressed', 'false');
      button.textContent = 'Play animation';
      figure.querySelector('img').src = figure.dataset[`poster${value === 'dark' ? 'Dark' : 'Light'}`];
    });
  }
  let stored;
  try { stored = localStorage.getItem('vive-theme'); } catch (_) {}
  applyTheme(stored === 'dark' || stored === 'light' ? stored : currentTheme(), false);
  theme.hidden = false;
  theme.addEventListener('click', () => applyTheme(currentTheme() === 'dark' ? 'light' : 'dark'));
  dark.addEventListener('change', () => {
    let saved; try { saved = localStorage.getItem('vive-theme'); } catch (_) {}
    if (!saved) applyTheme(dark.matches ? 'dark' : 'light', false);
  });
  const contents = document.querySelector('#chapter-navigation');
  const narrow = matchMedia('(max-width: 800px)');
  if (narrow.matches) contents.open = false;
  narrow.addEventListener('change', () => { contents.open = !narrow.matches; });
  const filter = document.querySelector('#chapter-search');
  const count = document.querySelector('#chapter-count');
  const ruleLink = document.querySelector('#rule-match');
  const links = [...document.querySelectorAll('.chapters a[href]')];
  const chapters = links.map(link => ({ link, text: document.querySelector(link.getAttribute('href'))?.closest('section')?.textContent.toLowerCase() || link.textContent.toLowerCase() }));
  function search() {
    const query = filter.value.trim().toLowerCase();
    const rule = document.getElementById(query);
    const exact = rule?.matches('.spec-body a[id]');
    ruleLink.parentElement.hidden = !exact;
    if (exact) {
      ruleLink.href = '#' + rule.id;
      ruleLink.textContent = 'Go to ' + filter.value.trim();
    }
    let shown = 0;
    for (const chapter of chapters) {
      const match = !query || chapter.text.includes(query);
      chapter.link.parentElement.hidden = !match;
      if (match) shown++;
    }
    count.textContent = query ? `${shown} of ${chapters.length} chapters match` : `${chapters.length} chapters`;
    if (exact) count.textContent = `Exact match and ${shown} matching chapters`;
    else if (!shown) count.textContent = 'No chapters match. Try a rule ID or a shorter phrase.';
  }
  filter.addEventListener('input', search); search();
  document.querySelector('.chapter-filter').hidden = false;
  document.addEventListener('keydown', event => {
    const typing = /INPUT|TEXTAREA|SELECT/.test(document.activeElement?.tagName || '');
    if (event.key === '/' && !typing && !event.metaKey && !event.ctrlKey) {
      event.preventDefault(); contents.open = true; filter.focus();
    } else if (event.key === 'Escape' && document.activeElement === filter) {
      filter.value = ''; search(); filter.blur();
    }
  });
  [ruleLink, ...links].forEach(link => link.addEventListener('click', () => { if (narrow.matches) contents.open = false; }));
  document.querySelectorAll('pre').forEach(pre => {
    const frame = document.createElement('div'); frame.className = 'code-frame';
    pre.replaceWith(frame); frame.append(pre);
    const label = document.createElement('span'); label.className = 'code-label';
    label.textContent = pre.querySelector('code')?.className.replace('language-', '') || 'reference';
    const button = document.createElement('button'); button.className = 'copy-code'; button.textContent = 'Copy';
    button.setAttribute('aria-label', `Copy ${label.textContent} example`);
    button.addEventListener('click', async () => {
      try {
        if (!navigator.clipboard?.writeText) throw new Error('Clipboard unavailable');
        await navigator.clipboard.writeText(pre.textContent);
        button.textContent = 'Copied'; say('Code copied.');
      } catch (_) { button.textContent = 'Select code'; say('Clipboard unavailable. Select and copy the code directly.'); }
      setTimeout(() => { button.textContent = 'Copy'; }, 1800);
    });
    frame.append(label, button);
  });
  document.querySelectorAll('[data-motion]').forEach(figure => {
    const button = figure.querySelector('button'); button.hidden = false;
    button.addEventListener('click', () => {
      if (reduced.matches) { say('Reduced motion is enabled; the static diagram remains visible.'); return; }
      const playing = button.getAttribute('aria-pressed') !== 'true';
      const suffix = currentTheme() === 'dark' ? 'Dark' : 'Light';
      figure.querySelector('img').src = figure.dataset[(playing ? 'animation' : 'poster') + suffix];
      button.setAttribute('aria-pressed', String(playing)); button.textContent = playing ? 'Pause animation' : 'Play animation';
    });
  });
  reduced.addEventListener('change', () => { if (reduced.matches) applyTheme(currentTheme(), false); });
  if ('IntersectionObserver' in window) {
    const observer = new IntersectionObserver(entries => {
      for (const entry of entries) if (entry.isIntersecting) {
        links.forEach(link => link.removeAttribute('aria-current'));
        links.find(link => link.hash === '#' + entry.target.querySelector('h2')?.id)?.setAttribute('aria-current', 'location');
      }
    }, { rootMargin: '-10% 0px -72% 0px' });
    document.querySelectorAll('.spec-body>section').forEach(section => observer.observe(section));
  }
})();
