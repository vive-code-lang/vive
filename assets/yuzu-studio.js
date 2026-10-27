(() => {
  'use strict';
  const root = document.documentElement;
  const theme = document.querySelector('#yuzu-theme');
  const motion = document.querySelector('#yuzu-motion');
  const status = document.querySelector('#yuzu-motion-status');
  const colorMedia = matchMedia('(prefers-color-scheme: dark)');
  const motionMedia = matchMedia('(prefers-reduced-motion: reduce)');
  let stored = null;
  try { stored = localStorage.getItem('vive-theme'); } catch {}
  function setTheme(value) {
    root.dataset.theme = value;
    theme.textContent = value === 'dark' ? 'Light' : 'Dark';
    theme.setAttribute('aria-label', `Switch to ${value === 'dark' ? 'light' : 'dark'} theme`);
    document.querySelector('meta[name="theme-color"]').content = getComputedStyle(root).getPropertyValue('--canvas').trim();
  }
  setTheme(['light', 'dark'].includes(stored) ? stored : colorMedia.matches ? 'dark' : 'light');
  theme.addEventListener('click', () => {
    stored = root.dataset.theme === 'dark' ? 'light' : 'dark';
    setTheme(stored);
    try { localStorage.setItem('vive-theme', stored); } catch {}
  });
  colorMedia.addEventListener('change', event => { if (!stored) setTheme(event.matches ? 'dark' : 'light'); });
  function setMotion(playing) {
    root.dataset.motion = playing ? 'on' : 'off';
    motion.setAttribute('aria-pressed', String(playing));
    motion.textContent = playing ? 'Pause the sway' : 'Play the sway';
    status.textContent = playing ? 'Motion playing' : motionMedia.matches ? 'Reduced motion enabled' : 'Motion paused';
    motion.disabled = motionMedia.matches;
  }
  setMotion(false);
  motion.addEventListener('click', () => setMotion(!motionMedia.matches && root.dataset.motion !== 'on'));
  motionMedia.addEventListener('change', () => setMotion(false));
})();
