// Shared configuration for documentation checks and asset rendering.
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const engine = process.env.BROWSER_ENGINE || 'chromium';
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const results = require('node:path').resolve(__dirname, '../playwright-report');

function launchBrowser(engine = 'chromium', executablePath = process.env[engine.toUpperCase() + '_PATH']) {
  return playwright[engine].launch({headless: true, executablePath});
}

function launchConfiguredBrowser() {
  return launchBrowser(engine, process.env.BROWSER_PATH);
}

module.exports = {launchBrowser, launchConfiguredBrowser, engine, origin, results};
