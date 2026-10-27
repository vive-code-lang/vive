/* Shared ambient-motion control; all reading features remain independent. */
(() => {
  const root = document.documentElement;
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const footer = document.querySelector('.footer,.spec-footer,.yuzu-footer,footer');
  if (!footer) return;
  const backdrop = document.createElement('div');
  backdrop.className = 'ambient-groove';
  backdrop.setAttribute('aria-hidden', 'true');
  for (let i = 0; i < 3; i++) backdrop.append(document.createElement('i'));
  document.body.prepend(backdrop);
  const button = document.createElement('button');
  button.type = 'button'; button.className = 'background-motion';
  footer.append(button);
  let saved;
  try { saved = localStorage.getItem('vive-ambient'); } catch {}
  function apply() {
    const playing = saved !== 'off' && !reduced.matches;
    root.dataset.ambient = playing ? 'on' : 'off';
    button.setAttribute('aria-pressed', String(playing));
    button.textContent = reduced.matches ? 'Reduced motion' : playing ? 'Pause background' : 'Play background';
    button.disabled = reduced.matches;
  }
  apply();
  button.addEventListener('click', () => {
    saved = root.dataset.ambient === 'on' ? 'off' : 'on';
    try { localStorage.setItem('vive-ambient', saved); } catch {}
    apply();
  });
  reduced.addEventListener('change', apply);
  document.addEventListener('visibilitychange', () => {
    backdrop.querySelectorAll('i').forEach(node => { node.style.animationPlayState = document.hidden ? 'paused' : ''; });
  });
})();
