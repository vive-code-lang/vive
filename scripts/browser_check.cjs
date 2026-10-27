/* Real browser inspection. Requires a local Playwright package; no full DOM snapshots. */
const fs = require('fs');
const path = require('path');
const assert = require('node:assert/strict');
const { createRequire } = require('node:module');
const root = path.resolve(__dirname, '..');
const localRequire = createRequire(path.join(root, 'package.json'));
let playwright;
try { playwright = localRequire('playwright'); }
catch {
  if (!process.env.PLAYWRIGHT_MODULE) throw new Error('Set PLAYWRIGHT_MODULE to an installed playwright module or run npm install --no-save playwright');
  playwright = require(process.env.PLAYWRIGHT_MODULE);
}
const origin = process.env.VIVE_DOCS_URL || process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const dest = path.join(root, 'docs/vive/results/screenshots');
fs.mkdirSync(dest, { recursive: true });

async function main() {
  const executablePath = process.env.CHROMIUM_PATH;
  const browser = await playwright.chromium.launch({ headless: true, ...(executablePath ? { executablePath } : {}) });
  const reports = [], errors = [];
  const page = await browser.newPage({ viewport: { width: 1440, height: 1000 }, colorScheme: 'light' });
  page.on('pageerror', e => errors.push(e.message));
  page.on('response', r => { if (r.status() >= 400) errors.push(`${r.status()} ${r.url()}`); });
  async function settle() { await page.evaluate(async () => { await document.fonts.ready; await Promise.all(document.getAnimations().filter(a => Number.isFinite(a.effect.getComputedTiming().iterations)).map(a => a.finished.catch(() => {}))); }); }
  await page.goto(origin); await settle();
  // Screenshot sanity: loud background then restore before any real capture.
  await page.evaluate(() => { document.body.style.background = '#cc2222'; });
  await page.screenshot({ path: path.join(dest, 'capture-preflight.png') });
  await page.evaluate(() => { document.body.style.background = ''; });
  const light = await page.screenshot({ path: path.join(dest, 'home-desktop-light.png'), fullPage: true });
  assert(light.length > 20000, 'Unexpectedly empty screenshot');
  await page.getByRole('button', { name: 'Run kernel' }).click();
  await page.waitForFunction(() => document.querySelector('#kernel-output').textContent === '285');
  await page.locator('#kernel-input').fill('0'); await page.locator('#run-kernel').click();
  assert.equal(await page.locator('#kernel-output').textContent(), '0');
  await page.locator('#kernel-input').fill('-1'); await page.locator('#run-kernel').click();
  assert.equal(await page.locator('#kernel-output').textContent(), 'Invalid');
  await page.locator('#kernel-input').fill('10'); await page.locator('#run-kernel').click();
  assert.equal(await page.locator('#kernel-output').textContent(), '285');
  await page.locator('#search').fill('SSH');
  await page.locator('#search-results a').first().waitFor();
  assert((await page.locator('#search-results a').count()) > 0);
  await page.locator('#search').fill('zzzznonexistent');
  await page.waitForFunction(() => document.querySelector('#search-results').textContent.includes('No matching'));
  await page.keyboard.press('Escape');
  assert(await page.locator('#search-results').isHidden());
  for (const theme of ['light', 'dark']) {
    await page.evaluate(t => { localStorage.setItem('vive-theme', t); document.documentElement.dataset.theme = t; }, theme);
    for (const [name, width, height] of [['desktop',1440,1000], ['laptop',1280,720], ['tablet',768,1024], ['mobile',375,812]]) {
      await page.setViewportSize({width,height});
      for (const route of ['/', '/docs/06-language-specification.html', '/docs/02-language-audit.html', '/docs/languages/018-rust.html', '/docs/14-size-optimization.html', '/docs/15-defra-baselines.html']) {
        await page.goto(origin + route); await settle();
        const geometry = await page.evaluate(() => ({
          width: innerWidth, scroll: document.documentElement.scrollWidth, h1: document.querySelector('h1')?.textContent,
          font: getComputedStyle(document.body).fontFamily,
          loaded: document.fonts.check('19px SourceSans'),
          theme: document.documentElement.dataset.theme,
          animationsDisabled: !matchMedia('(prefers-reduced-motion: reduce)').matches || [...document.querySelectorAll('*')].every(e => getComputedStyle(e).animationName === 'none')
        }));
        assert(geometry.h1); assert(geometry.scroll <= geometry.width + 1, JSON.stringify({route,name,theme,geometry}));
        assert.equal(geometry.theme, theme); assert(geometry.loaded);
        if (name === 'laptop' && route === '/') assert(await page.locator('.artifact-sheet').evaluate(e => e.getBoundingClientRect().bottom <= innerHeight), 'Evidence summary must fit a small laptop viewport');
        const label = route === '/' ? 'home' : route.includes('specification') ? 'spec' : route.includes('audit') ? 'audit' : route.includes('size-optimization') ? 'size' : route.includes('defra-baselines') ? 'defra-baselines' : 'dossier';
        await page.screenshot({ path: path.join(dest, `${label}-${name}-${theme}.png`), fullPage: route === '/' });
        reports.push({route,viewport:name,theme,geometry});
        if (width < 900 && route !== '/') {
          await page.locator('.menu-toggle').click(); assert.equal(await page.locator('.menu-toggle').getAttribute('aria-expanded'),'true');
          assert(await page.locator('#navigation').isVisible()); await page.keyboard.press('Escape');
          assert(await page.locator('#navigation').isHidden());
        }
      }
    }
  }
  await page.emulateMedia({reducedMotion:'reduce'}); await page.goto(origin);
  assert.equal(await page.locator('.overview-intro').evaluate(e => getComputedStyle(e).animationName), 'none');
  // All generated pages render with one h1 and no broken internal asset responses.
  const files = [];
  function walk(dir) { for (const entry of fs.readdirSync(dir,{withFileTypes:true})) { const p=path.join(dir,entry.name); if(entry.isDirectory()) walk(p); else if(p.endsWith('.html')) files.push(p); } }
  walk(path.join(root,'site/docs'));
  for (const file of files) {
    const route = '/' + path.relative(path.join(root,'site'),file).split(path.sep).join('/');
    await page.goto(origin + route);
    assert.equal(await page.locator('h1').count(),1,route);
  }
  const engineVersion = browser.version();
  await browser.close();
  const report = {engine:'Chromium via Playwright', engineVersion, note:'Chrome DevTools MCP unavailable; real browser fallback used', pagesOpened:files.length, matrix:reports, errors};
  fs.writeFileSync(path.join(root,'docs/vive/results/browser.json'),JSON.stringify(report,null,2)+'\n');
  assert.deepEqual(errors,[]);
  console.log(`Chromium: ${files.length} documentation pages; ${reports.length} theme/viewport captures; live Wasm, search, menu and reduced motion pass`);
}
main().catch(error => { console.error(error); process.exit(1); });
