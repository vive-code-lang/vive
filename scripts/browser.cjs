// Shared configuration for documentation checks and asset rendering.
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';

function launchBrowser(engine = 'chromium', executablePath = process.env[engine.toUpperCase() + '_PATH']) {
  return playwright[engine].launch({headless: true, executablePath});
}

module.exports = {launchBrowser, origin};
