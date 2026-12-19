# Hence static site

The generator turns the repository's English Markdown and contract examples into static HTML, CSS and JavaScript. You need Git, Python 3.11+ and the packages in `website/requirements.txt`. The site serves Manrope locally with its license. The build runs without Lean or Node.js.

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

A successful build replaces `dist/site/`. The checker validates language metadata, internal links, anchors, titles, sitemap coverage, search controls and index entries. External sites and contract verification have separate checks.

## GitHub Pages

Under **Settings → Pages → Build and deployment → Source**, select **GitHub Actions**. The [workflow](../.github/workflows/pages.yml) tests pull requests and publishes from `main` on push or manual dispatch. It reads the Pages URL, including the repository prefix or custom domain, and uploads only `dist/site/`.

To reproduce the workflow's commit-specific source links locally, set `--repository` to the HTTPS repository URL and `--revision` to the output of `git rev-parse HEAD`. Without a repository URL the generator includes local text copies of linked sources.

Canonical links, Open Graph metadata and `sitemap.xml` use `--base-url`. Sites under a repository prefix cannot set the host's root `robots.txt`. You can submit the sitemap URL directly to search engines.

## Adding a page

Start a Markdown file under `docs/` with a level-one heading and a short introduction. The generator preserves subdirectories, so `docs/guides/pools.md` becomes `docs/guides/pools/`. Use relative links to Markdown pages and tracked files. Stage new sources in Git before building. The generator also includes documentation under `scripts/`, `examples/`, `bench/` and `experiment/`, and follows links to other Markdown pages.

Second- and third-level headings populate the table of contents. Set the order of the main sections in `SECTIONS` in `website/build.py`. The sidebar picks up unlisted pages automatically. The renderer supports CommonMark, tables, strikethrough and standalone anchors. It escapes other embedded HTML.

## Landing page and search

Edit `website/home.html` for the landing page and `website/layout.html` for shared markup. The landing page loads only the interactive rounding example in `assets/quote.js`. In the documentation, click Search or press `/`, `Ctrl K` or `⌘ K`. The browser loads `search.json` on first use and ranks results locally.

The generator extracts the example from `examples/auto/curves/ExactOut.hence` and checks it against the [Balancer walkthrough](../docs/amm.md). After changing the example, run the verification commands in the walkthrough.
