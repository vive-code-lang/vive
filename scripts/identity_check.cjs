/* Exercise the Vive identity, theme preference, downloads and 404 in a real browser. */
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const engine = process.env.BROWSER_ENGINE || 'chromium';
const executablePath = process.env.BROWSER_PATH || process.env.CHROMIUM_PATH;
const dest = path.join(root, 'docs/vive/results/screenshots');
fs.mkdirSync(dest, {recursive: true});

async function main() {
  const browser = await playwright[engine].launch({headless: true, ...(executablePath ? {executablePath} : {})});
  const errors = [], matrix = [], origins = new Set();
  try {
    const page = await browser.newPage({viewport: {width: 1440, height: 960}, reducedMotion: 'reduce'});
    page.on('pageerror', e => errors.push(e.message));
    page.on('request', r => origins.add(new URL(r.url()).origin));
    page.on('response', r => {
      if (r.status() >= 400 && !r.url().endsWith('/missing/deep/vive-page')) errors.push(`${r.status()} ${r.url()}`);
    });
    await page.goto(origin);
    await page.evaluate(() => {
      localStorage.removeItem('vive-theme');
      localStorage.setItem('vive-theme', 'dark');
    });
    await page.reload();
    assert.equal(await page.locator('html').getAttribute('data-theme'), 'dark');
    assert.equal(await page.evaluate(() => localStorage.getItem('vive-theme')), 'dark');
    assert.equal(await page.getByRole('link', {name: 'Vive research home'}).count(), 1);
    await page.getByRole('button', {name: 'Run kernel'}).click();
    await page.waitForFunction(() => document.querySelector('#kernel-output').textContent === '285');
    for (const theme of ['light', 'dark']) {
      await page.evaluate(t => localStorage.setItem('vive-theme', t), theme);
      for (const [name, width, height] of [['desktop',1440,960], ['laptop',1280,720], ['tablet',768,1024], ['mobile',375,812], ['small-mobile',320,812]]) {
        await page.setViewportSize({width, height});
        for (const route of ['/brand/', '/docs/16-vive-identity.html', '/missing/deep/vive-page']) {
          const response = await page.goto(origin + route);
          if (route.includes('missing')) assert.equal(response.status(), 404);
          else assert([200, 304].includes(response.status()), `Unexpected document status ${response.status()}`);
          await page.evaluate(async () => {
            await document.fonts.ready;
            const images = [...document.images];
            for (const img of images) img.loading = 'eager';
            await Promise.all(images.map(img => img.decode()));
          });
          assert.equal(await page.locator('h1').count(), 1);
          assert((await page.title()).includes('Vive'));
          const geometry = await page.evaluate(() => ({width: innerWidth, scrollWidth: document.documentElement.scrollWidth, theme: document.documentElement.dataset.theme}));
          assert(geometry.scrollWidth <= width + 1, JSON.stringify({route, name, theme, geometry}));
          assert.equal(geometry.theme, theme);
          assert.equal(await page.locator('.vive-mascot-mark').evaluate(e => e.complete && e.naturalWidth > 0 && getComputedStyle(e).animationName === 'none'), true);
          if (route === '/brand/') {
            const targets = await page.locator('.identity-tile figcaption a, .motion-samples a, .brand-library .overview-table a, .identity-downloads a, .footer a').evaluateAll(links => links.map(a => ({label: a.textContent.trim(), width: a.getBoundingClientRect().width, height: a.getBoundingClientRect().height})));
            assert(targets.every(a => a.width >= 43.5 && a.height >= 43.5), JSON.stringify({name, targets}));
          }
          matrix.push({route, viewport: name, theme, ...geometry});
          if (route === '/brand/' && ['desktop', 'mobile'].includes(name)) {
            await page.screenshot({path: path.join(dest, `vive-brand-${engine}-${name}-${theme}.png`), fullPage: true});
            if (name === 'desktop') await page.screenshot({path: path.join(dest, `vive-brand-${engine}-hero-${theme}.png`)});
          }
          if (route.includes('missing') && name === 'desktop') {
            await page.screenshot({path: path.join(dest, `vive-404-${engine}-${theme}.png`)});
          }
        }
      }
    }
    await page.goto(origin + '/brand/');
    const downloadPromise = page.waitForEvent('download');
    await page.getByRole('link', {name: 'Download the complete kit'}).click();
    const download = await downloadPromise;
    assert.equal(download.suggestedFilename(), 'vive-brand-kit.zip');
    assert.equal(await download.failure(), null);
    await page.locator('summary', {hasText: 'See the real CLI walkthrough'}).click();
    assert(await page.locator('.cli-preview').isVisible());
    assert((await page.locator('.cli-preview').evaluate(img => img.currentSrc)).endsWith('vive-cli-poster.png'));
    await page.locator('#search').fill('Vive identity');
    await page.locator('#search-results a').first().waitFor();
    assert(await page.locator('#search-results a[href$="16-vive-identity.html"]').count() > 0);
    const staticContext = await browser.newContext({javaScriptEnabled: false});
    const staticPage = await staticContext.newPage();
    await staticPage.goto(origin + '/brand/');
    assert.equal(await staticPage.getByRole('link', {name: 'Download the complete kit'}).count(), 1);
    await staticContext.close();
    assert.deepEqual(errors, []);
    assert.deepEqual([...origins], [new URL(origin).origin]);
    const report = {engine, version: browser.version(), scope: 'Vive identity gallery, naming notes and nested 404; persisted theme preference; real ZIP download; local search; real Wasm; reduced motion; no-JS downloads', matrix, download: download.suggestedFilename(), errors, requestOrigins: [...origins]};
    fs.writeFileSync(path.join(root, `docs/vive/results/vive-identity-${engine}.json`), JSON.stringify(report, null, 2) + '\n');
    console.log(`${engine}: ${matrix.length} identity/theme/viewport cases, actual ZIP download, persisted theme preference, nested 404, search and Wasm passed`);
  } finally {await browser.close();}
}
main().catch(e => {console.error(e); process.exit(1);});
