# Hence static site

The generator turns the repository's English Markdown and contract examples into static HTML, CSS and JavaScript. You need Git, Python 3.11+ and the packages in `website/requirements.txt`. The site serves Manrope and IBM Plex Mono locally with their licenses. The build runs without Lean or Node.js.

## Local preview

Run these commands from the root of a Git checkout or an unpacked alpha release containing `alpha.json`.

```sh
python3 -m venv .work/site-env
. .work/site-env/bin/activate
python3 -m pip install -r website/requirements.txt
python3 website/build.py
python3 website/check.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory dist/site
```

Open `http://localhost:8000/` or `http://localhost:8000/docs/`. Use HTTP because browsers can block the search index over `file://`. To test a different deployment URL, pass the full public URL including any repository prefix to `--base-url`.

A successful build replaces `dist/site/`. The checker validates the release link and version on every page, language metadata, internal links, anchors, titles, sitemap coverage, search controls and index entries. External sites and contract verification have separate checks.

For a browser check, leave the preview running and run the following commands in another terminal. Playwright is only used during testing.

```sh
npm install --prefix .work/browser playwright
.work/browser/node_modules/.bin/playwright install chromium
NODE_PATH="$PWD/.work/browser/node_modules" node website/check-layout.cjs
```

Set `SITE_URL` for another preview or `CHROMIUM_PATH` for a local Chromium executable. The check loads the fonts, decodes the images and tests the code cards, chart and table at 30 widths. See the [landing page review](landing-review.md) for the cases and screenshot comparisons.

## GitHub Pages

The header reads the CLI version from [package.json](../package.json) and links to the [release guide](../docs/alpha.md). The build checks that its heading matches the package version. The Release section also includes the [supported profiles](../docs/status.md) and [trust assumptions](../docs/trust.md).

The workflow builds the [npm CLI](../npm/README.md) and tests an offline installation before adding it to the site. To preview the same download locally, run `npm run bundle` in a Git checkout and then `python3 website/build.py --with-cli`. This adds the package and its SHA-256 checksum under `downloads/` and includes the complete installation command in the first guide. The [tagged GitHub assets](../ALPHA.3.md#published-files) have their own checksums. A plain site build skips packaging and shows instructions for installing from Git or a local archive.

Under **Settings → Pages → Build and deployment → Source**, select **GitHub Actions**. The [workflow](../.github/workflows/pages.yml) tests pull requests and publishes from `main` on push or manual dispatch. It reads the Pages URL, including the repository prefix or custom domain, and uploads only `dist/site/`.

To reproduce the workflow's commit-specific source links locally, set `--repository` to the HTTPS repository URL and `--revision` to the output of `git rev-parse HEAD`. With a repository URL, source archive links point to that revision. Local builds copy linked source files as text and include a source archive from Git HEAD or the unpacked release manifest. Commit changes before distributing a local preview.

Canonical links, Open Graph metadata and `sitemap.xml` use `--base-url`. Sites under a repository prefix cannot set the host's root `robots.txt`. You can submit the sitemap URL directly to search engines.

## Adding a guide

Add the Markdown path and short navigation title to `SECTIONS` in `website/build.py`. Only listed guides appear in navigation, search and the sitemap. Other files stay available as linked sources. Keep engineering notes in the repository. Stage new files before building.

Open a guide with a level-one heading and the task the reader can complete. Show a runnable contract, a command, its expected result and a failure case. Second- and third-level headings form the table of contents. Relative links to guides become page links. A link to the repository root (`../`) in a guide resolves to the source archive. The renderer supports CommonMark, tables, strikethrough and standalone anchors.

## Examples and benchmarks

The landing page uses static HTML and CSS. Edit `website/home.html` for the layout and Solidity snippet and `website/layout.html` for shared markup. JavaScript is confined to documentation. Press `/`, `Ctrl K` or `⌘ K` to load the local index on demand.

The builder checks the full method against the incidents guide and extracts the two rules from [ShareBurn.hence](../examples/auto/incidents/ShareBurn.hence). After changing it, [verify the quote](../docs/incidents.md#verify-the-quote). The hero embeds [withdrawal.svg](withdrawal.svg) directly so its labels use the page fonts. Its steps show the minimum burn at 500 assets per share. Keep the chart, worked example and link preview in sync when changing the numbers.

The [no-arbitrage guide](../docs/no-arbitrage.md) quotes a theorem from [NoArbitrage.lean](../examples/pools/NoArbitrage.lean). The builder checks the excerpt. Run `hence demo arbitrage` to check the proof and the route in the installed package. The browser test follows the landing page link and checks that searching for “arbitrage” finds the guide first.

Run `python3 website/gas.py` to check the tables against recorded receipts. After refreshing the [benchmarks](../docs/gas.md), run `python3 website/gas.py --write` and review the totals, labels and copy before committing. The builder checks all eight workloads on every build. The landing table uses the same pool data as the guide.
