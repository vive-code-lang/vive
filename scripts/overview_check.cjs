/* Exercise the overview against the raw evidence, in a real browser. */
const fs = require('fs');
const path = require('path');
const assert = require('node:assert/strict');
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const origin = process.env.VIVE_DOCS_URL || process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const engine = process.env.BROWSER_ENGINE || 'chromium';
const read = name => JSON.parse(fs.readFileSync(path.join(root, 'docs/vive', name), 'utf8'));
const arithmetic = read('results/size-optimization.json').artifacts;
const sharing = read('results/generic-sharing.json').artifacts;
const coverage = read('data/coverage.json');
const format = value => value.toLocaleString('en-US');
const dest = path.join(root, 'docs/vive/results/screenshots');

async function main() {
  const executable = process.env.BROWSER_PATH || (engine === 'chromium' ? process.env.CHROMIUM_PATH : undefined);
  const browser = await playwright[engine].launch({headless: true, ...(executable ? {executablePath: executable} : {})});
  const errors = [], network = new Set(), matrix = [];
  try {
    const page = await browser.newPage({viewport: {width: 1440, height: 1000}, reducedMotion: 'reduce'});
    page.on('pageerror', error => errors.push(error.message));
    page.on('response', response => { if (response.status() >= 400) errors.push(`${response.status()} ${response.url()}`); });
    page.on('request', request => network.add(new URL(request.url()).origin));
    await page.goto(origin);
    await page.evaluate(() => document.fonts.ready);
    for (const [profile, name] of [['speed', 'candidate-O3'], ['size', 'candidate-Os']]) {
      const expected = arithmetic.find(row => row.name === name);
      await page.locator(`[data-profile="${profile}"]`).click();
      assert.equal(await page.locator('#artifact-value').textContent(), format(expected.bytes));
      assert.equal(await page.locator('#warm-timing').textContent(), format(Math.round(expected.timing.median_ns)) + ' ns/call');
      assert.equal(await page.locator(`[data-profile="${profile}"]`).getAttribute('aria-pressed'), 'true');
      assert.equal(await page.locator('#artifact-hash').textContent(), expected.attribution.sha256.slice(0, 12));
    }
    for (const count of [1, 8, 32, 64]) {
      await page.locator(`[data-layout="${count}"]`).click();
      for (const [selector, implementation] of [['shared', 'candidate-shared'], ['hybrid', 'candidate-hybrid'], ['specialized', 'rust-monomorphized-proven']]) {
        const row = sharing.find(item => item.implementation === implementation && item.layouts === count);
        assert.equal(await page.locator(`#${selector}-bytes`).textContent(), format(row.bytes) + ' B');
      }
    }
    await page.locator('.data-disclosure summary').click();
    assert.equal(await page.locator('.overview-table tbody tr').count(), 4);
    await page.locator('.data-disclosure summary').click();
    const visible = () => page.locator('.language-entry:visible').count();
    assert.equal(await visible(), 12);
    await page.locator('#show-languages').click(); assert.equal(await visible(), coverage.length);
    await page.locator('#show-languages').click(); assert.equal(await visible(), 12);
    await page.locator('#language-search').fill('rust'); assert.equal(await visible(), 1);
    assert((await page.locator('.language-entry:visible').getAttribute('href')).includes('018-rust'));
    await page.locator('#language-search').fill('not-a-real-language');
    assert.equal(await visible(), 0); assert(await page.locator('#language-empty').isVisible());
    await page.locator('#language-search').fill('');
    await page.locator('#language-status').selectOption('gaps');
    assert.equal(await visible(), coverage.filter(row => row.review_status !== 'reviewed').length);
    await page.locator('#language-status').selectOption('all'); assert.equal(await visible(), 12);
    await page.locator('#search').fill('resource'); await page.locator('#search-results a').first().waitFor();
    await page.keyboard.press('Escape'); assert(await page.locator('#search-results').isHidden());
    for (const [input, output] of [['10','285'], ['0','0'], ['10000','333283335000'], ['-1','Invalid'], ['','Invalid']]) {
      await page.locator('#kernel-input').fill(input); await page.locator('#run-kernel').click();
      await page.waitForFunction(expected => document.querySelector('#kernel-output').textContent === expected, output);
    }
    // Keyboard activation uses native buttons; no pointer event is required.
    await page.locator('[data-profile="speed"]').focus(); await page.keyboard.press('Enter');
    assert.equal(await page.locator('[data-profile="speed"]').getAttribute('aria-pressed'), 'true');
    await page.locator('[data-profile="size"]').click();
    for (const theme of ['light', 'dark']) {
      await page.evaluate(t => localStorage.setItem('vive-theme', t), theme);
      for (const [name, width, height] of [['desktop',1440,1000], ['laptop',1280,720], ['tablet',768,1024], ['mobile',375,812], ['small-mobile',320,812]]) {
        await page.setViewportSize({width, height}); await page.goto(origin); await page.evaluate(() => document.fonts.ready);
        const geometry = await page.evaluate(() => ({
          width: innerWidth, scroll: document.documentElement.scrollWidth,
          theme: document.documentElement.dataset.theme,
          summaryBottom: document.querySelector('.artifact-sheet').getBoundingClientRect().bottom,
          buttons: [...document.querySelectorAll('button')].filter(e => e.getClientRects().length).map(e => ({label: e.textContent.trim(), height: e.getBoundingClientRect().height})),
          animation: getComputedStyle(document.querySelector('.overview-intro')).animationName,
        }));
        assert(geometry.scroll <= width + 1, JSON.stringify({name, theme, geometry}));
        assert.equal(geometry.theme, theme); assert.equal(geometry.animation, 'none');
        assert(geometry.buttons.every(button => button.height >= 43.5), JSON.stringify(geometry.buttons));
        if (name === 'laptop') assert(geometry.summaryBottom <= height, JSON.stringify(geometry));
        await page.screenshot({path: path.join(dest, `overview-${engine}-${name}-${theme}.png`)});
        matrix.push({viewport: name, theme, width, scrollWidth: geometry.scroll, summaryBottom: geometry.summaryBottom});
      }
      await page.setViewportSize({width:1440,height:1000}); await page.goto(origin); await page.evaluate(() => document.fonts.ready);
      for (const [name, selector] of [['sharing','#binary-size'], ['research','#research'], ['defra','#defradb']]) {
        await page.locator(selector).screenshot({path: path.join(dest,`overview-${engine}-${name}-${theme}.png`)});
      }
    }
    assert.deepEqual(errors, []);
    assert.deepEqual([...network], [new URL(origin).origin]);
    // All dossier links and the static comparison survive without JavaScript.
    const staticContext = await browser.newContext({javaScriptEnabled:false});
    const staticPage = await staticContext.newPage(); await staticPage.goto(origin);
    assert.equal(await staticPage.locator('.language-entry:visible').count(), 100);
    assert.equal(await staticPage.locator('h1').count(), 1); await staticContext.close();
    const report = {engine, version:browser.version(), scope:'Overview: actual result values, filtering, keyboard activation, real Wasm, both themes, no-JS content, local-only requests', matrix, errors, requestOrigins:[...network], recordedAt:new Date().toISOString()};
    fs.writeFileSync(path.join(root,`docs/vive/results/overview-${engine}.json`), JSON.stringify(report,null,2)+'\n');
    console.log(`${engine}: evidence values, 100-dossier filtering, keyboard, Wasm, 10 theme/viewport cases, static fallback and local-only requests passed`);
  } finally { await browser.close(); }
}
main().catch(error => {console.error(error); process.exit(1);});
