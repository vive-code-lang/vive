(() => {
  'use strict';
  const root=document.documentElement;
  const palettes=JSON.parse(document.getElementById('theme-data').textContent).palettes;
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let dark=matchMedia('(prefers-color-scheme: dark)').matches;
  let active='clover',moving=!reduced.matches;
  function apply() {
    const p=palettes[active];
    root.style.setProperty('--concept-ink',p.light.text);root.style.setProperty('--concept-paper',p.light.canvas);
    root.style.setProperty('--concept-main',p.light.primary);root.style.setProperty('--concept-accent',p.light.secondary);
    root.style.setProperty('--concept-night',p.dark.canvas);root.dataset.studioTheme=dark?'dark':'light';
    const button=document.getElementById('studio-theme');button.textContent=dark?'Light':'Dark';button.setAttribute('aria-label',`Switch to ${dark?'light':'dark'} theme`);
    document.querySelectorAll('[data-palette]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.palette===active)));
    document.body.dataset.motion=moving&&!reduced.matches?'on':'off';
    const motion=document.getElementById('motion-toggle');motion.disabled=reduced.matches;motion.textContent=reduced.matches?'Motion off (system preference)':moving?'Pause animation':'Play animation';motion.setAttribute('aria-pressed',String(moving&&!reduced.matches));
  }
  document.getElementById('studio-theme').addEventListener('click',()=>{dark=!dark;apply()});
  document.querySelectorAll('[data-palette]').forEach(b=>b.addEventListener('click',()=>{active=b.dataset.palette;apply()}));
  document.querySelectorAll('[data-preview-config]').forEach(b=>b.addEventListener('click',()=>{active=b.dataset.previewConfig;dark=b.dataset.previewScheme==='dark';apply()}));
  document.getElementById('motion-toggle').addEventListener('click',()=>{moving=!moving;apply()});
  reduced.addEventListener('change',()=>{if(reduced.matches)moving=false;apply()});
  document.querySelectorAll('[data-copy-palette]').forEach(b=>b.addEventListener('click',async()=>{
    const value=JSON.stringify(palettes[b.dataset.copyPalette],null,2);
    try{await navigator.clipboard.writeText(value);document.getElementById('theme-copy-status').textContent=palettes[b.dataset.copyPalette].name+' light/dark configuration copied.';}
    catch{document.getElementById('theme-copy-status').textContent='Clipboard unavailable; use the JSON download beside this button.';}
  }));
  apply();
})();
