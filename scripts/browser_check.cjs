/* Real browser inspection. Requires a local Playwright package; no full DOM snapshots. */
const fs = require('fs');
const path = require('path');
const assert = require('node:assert/strict');
const {launchConfiguredBrowser, engine, origin, results} = require('./browser.cjs');
const dest = path.join(results, 'screenshots');
fs.mkdirSync(dest, { recursive: true });

const routes = {
  home: '/',
  quickstart: '/docs/first-program.html',
  atlas: '/atlas.html',
  proposal: '/docs/06-language-specification.html',
  audit: '/docs/02-language-audit.html',
  dossier: '/docs/languages/018-rust.html',
  size: '/docs/14-size-optimization.html',
  baselines: '/docs/15-defra-baselines.html',
};

async function checkDemo(page) {
  const run = page.getByRole('button', {name: 'Run kernel'});
  if (!await run.count()) {
    assert(await page.getByText(/Install Clang with the wasm32 target/).isVisible());
    return 'Wasm setup instructions';
  }
  for (const [input, output] of [['10', '285'], ['0', '0'], ['-1', 'Invalid']]) {
    await page.locator('#kernel-input').fill(input);
    await run.click();
    await page.waitForFunction(expected => document.querySelector('#kernel-output').textContent === expected, output);
  }
  return 'Wasm execution';
}

async function checkReader(browser) {
  const reports = [], errors = [];
  const page = await browser.newPage({ viewport: { width: 1440, height: 1000 }, colorScheme: 'light' });
  page.on('pageerror', e => errors.push(e.message));
  page.on('response', r => { if (r.status() >= 400) errors.push(`${r.status()} ${r.url()}`); });
  async function settle() { await page.evaluate(async () => { await document.fonts.ready; await Promise.all(document.getAnimations().filter(a => Number.isFinite(a.effect.getComputedTiming().iterations)).map(a => a.finished.catch(() => {}))); }); }
  await page.goto(origin); await settle();
  // Screenshot sanity: loud background then restore before any real capture.
  await page.evaluate(() => { document.body.style.background = '#cc2222'; });
  await page.screenshot({ path: path.join(dest, `${engine}-capture-preflight.png`) });
  await page.evaluate(() => { document.body.style.background = ''; });
  const light = await page.screenshot({ path: path.join(dest, `${engine}-home-desktop-light.png`), fullPage: true });
  assert(light.length > 20000, 'Unexpectedly empty screenshot');

  await page.locator('main a[href$="first-program.html"]').first().press('Enter');
  await page.waitForURL(origin + routes.quickstart);
  await page.locator('#search').fill('surface specification');
  const spec = page.locator('#search-results a').first();
  assert.equal(await spec.locator('.result-kind').innerText(), 'Maintained specification');
  await spec.press('Enter');
  await page.waitForURL(origin + '/surface/spec/SPEC.html');

  for (const [query, route, id] of [
    ['SF-001', '/docs/surface/FEATURES.html', 'sf-001'],
    ['check what the reader sees', '/docs/documentation.html', 'check-what-the-reader-sees'],
  ]) {
    await page.goto(origin);
    await page.locator('#search').fill(query);
    await page.locator('#search-results a').first().press('Enter');
    await page.waitForURL(origin + route + '#' + id);
    assert.equal(await page.locator('#' + id).count(), 1);
  }

  await page.goto(origin);
  await page.locator('#search').fill('18. Rust');
  const history = page.locator('#search-results a[href$="018-rust.html"]');
  assert.equal(await history.locator('.result-kind').innerText(), 'Feasibility archive');
  await page.keyboard.press('Escape');
  await page.locator('a[href$="atlas.html"]:visible').first().press('Enter');
  await page.waitForURL(origin + routes.atlas);
  const archiveDemo = await checkDemo(page);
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
      for (const [label, route] of Object.entries(routes)) {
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
        if (name === 'laptop' && route === routes.atlas) assert(await page.locator('.artifact-sheet').evaluate(e => e.getBoundingClientRect().bottom <= innerHeight), 'Evidence summary must fit a small laptop viewport');
        await page.screenshot({ path: path.join(dest, `${engine}-${label}-${name}-${theme}.png`), fullPage: route === '/' || route === routes.atlas });
        reports.push({route,viewport:name,theme,geometry});
        if (width < 900 && route !== routes.atlas) {
          await page.locator('.menu-toggle').click(); assert.equal(await page.locator('.menu-toggle').getAttribute('aria-expanded'),'true');
          assert(await page.locator('#navigation').isVisible()); await page.keyboard.press('Escape');
          assert(await page.locator('#navigation').isHidden());
        }
      }
    }
  }
  await page.emulateMedia({reducedMotion:'reduce'}); await page.goto(origin + routes.atlas);
  assert.equal(await page.locator('.overview-intro').evaluate(e => getComputedStyle(e).animationName), 'none');
  const response = await page.request.get(origin + '/assets/search.json');
  const index = await response.json();
  const guides = new Set(index.filter(row => row.primary).map(row => '/' + row.url));
  guides.add('/');
  const archiveSample = Object.values(routes).filter(route => !guides.has(route));
  for (const route of guides) {
    await page.goto(origin + route);
    assert.equal(await page.locator('h1').count(),1,route);
  }
  const report = {engine, engineVersion: browser.version(), guideRoutesOpened: guides.size, archiveSample, archiveDemo, matrix: reports, errors};
  fs.writeFileSync(path.join(results, `browser-${engine}.json`), JSON.stringify(report,null,2)+'\n');
  assert.deepEqual(errors,[]);
  console.log(`${engine}: ${guides.size} guide and specification routes, ${archiveSample.length} archive routes, ${reports.length} theme/viewport captures, ${archiveDemo}, search, menu and reduced motion passed`);
}
async function main() {
  const browser = await launchConfiguredBrowser();
  try {
    await checkReader(browser);
  } finally {
    await browser.close();
  }
}
main().catch(error => { console.error(error); process.exit(1); });
