// Optional browser test. Only website/assets is copied to the published site.
const { chromium } = require('playwright');
const assert = require('node:assert/strict');

const widths = [320, 360, 375, 390, 400, 401, 414, 428, 480, 600, 620, 621, 768, 780, 781,
                800, 810, 900, 901, 950, 951, 1024, 1100, 1101, 1120, 1280, 1366, 1440, 1600, 1920];

async function check(browser) {
  const page = await browser.newPage();
  await page.goto(process.env.SITE_URL || 'http://127.0.0.1:8000/');
  await page.evaluate(async () => {
    await document.fonts.ready;
    for (const family of ['Manrope', 'Plex Mono']) {
      const loaded = await document.fonts.load('16px "' + family + '"');
      if (!loaded.length) throw Error('Missing font ' + family);
    }
    await Promise.all(Array.from(document.images, img => img.decode()));
  });
  assert.equal(await page.locator('.sample pre').count(), 2);
  assert.match(await page.locator('.sample h3').first().textContent(), /^Solidity/);
  assert.match(await page.locator('.sample h3').last().textContent(), /^Hence/);
  for (const width of widths) {
    await page.setViewportSize({ width, height: 800 });
    const errors = await page.evaluate(() => {
      const failures = [];
      for (const e of document.querySelectorAll('html, .bar, h1, .actions, .ledger div, .sample, pre, pre code, .result, .proof, .cycle, .route, .numbers')) {
        if (e.scrollWidth > e.clientWidth || (e.matches('pre, pre code') && e.scrollHeight > e.clientHeight))
          failures.push((e.className || e.tagName) + ' overflows');
      }
      for (const selector of ['.sample h3', '.sample pre', '.result', '.detail']) {
        const [left, right] = Array.from(document.querySelectorAll(selector), e => e.getBoundingClientRect());
        if (left.right >= right.left || Math.abs(left.top - right.top) > 1)
          failures.push('misaligned columns at ' + selector);
      }
      for (const mark of document.querySelectorAll('.sample mark')) {
        const box = mark.closest('.sample').getBoundingClientRect();
        if (mark.getClientRects().length !== 1 || parseFloat(getComputedStyle(mark).fontSize) < 12)
          failures.push('split or unreadable expression ' + mark.textContent);
        for (const rect of mark.getClientRects()) {
          if (rect.left < box.left + 5 || rect.right > box.right - 5)
            failures.push('clipped highlight ' + mark.textContent);
        }
      }
      const chart = document.querySelector('.figure svg').getBoundingClientRect();
      for (const label of document.querySelectorAll('.figure text')) {
        const rect = label.getBoundingClientRect();
        if (rect.left < chart.left || rect.right > chart.right || rect.top < chart.top || rect.bottom > chart.bottom)
          failures.push('clipped chart label ' + label.textContent);
      }
      if (innerWidth === 1280 && document.querySelector('.correct code').getBoundingClientRect().bottom > innerHeight)
        failures.push('invariant below the fold');
      return failures;
    });
    assert.deepEqual(errors, [], width + 'px ' + errors.join(', '));
  }
  console.log('Checked fonts, images and layout at ' + widths.length + ' widths');
  await page.locator('#protocol-proofs .more').click();
  assert.match(new URL(page.url()).pathname, /\/docs\/checking\/properties\/$/);
  assert.match(await page.locator('article .language-hence').last().innerText(), /./);
  await page.locator('#find').click();
  await page.locator('dialog input').fill('nondecreasing(');
  const result = page.locator('dialog a').first();
  await result.waitFor();
  assert.match(await result.getAttribute('href'), /\/docs\/#prove-an-extra-rule$/);
  console.log('Checked the link to the properties and a search result');
}

(async () => {
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM_PATH });
  try { await check(browser); } finally { await browser.close(); }
})();
