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

To reproduce the workflow's commit-specific source links locally, set `--repository` to the HTTPS repository URL and `--revision` to the output of `git rev-parse HEAD`. With a repository URL the first guide links to a source archive for that revision. Local builds copy linked source files as text and include a source archive from Git HEAD or the unpacked release manifest. Commit changes before distributing a local preview.

Canonical links, Open Graph metadata and `sitemap.xml` use `--base-url`. Sites under a repository prefix cannot set the host's root `robots.txt`. You can submit the sitemap URL directly to search engines.

## Adding a guide

Add the Markdown path and short navigation title to `SECTIONS` in `website/build.py`. Only listed guides appear in navigation, search and the sitemap. Other files stay available as linked sources. Keep engineering notes in the repository. Stage new files before building.

Open a guide with a level-one heading and the task the reader can complete. Show a runnable contract, a command, its expected result and a failure case. Second- and third-level headings form the table of contents. Relative links to guides become page links. The first guide links to the source archive through the repository root (`../`). The renderer supports CommonMark, tables, strikethrough and standalone anchors.

## Examples and benchmarks

The landing page uses static HTML and CSS. Edit `website/home.html` for the layout and Solidity snippet and `website/layout.html` for shared markup. JavaScript is confined to documentation. Press `/`, `Ctrl K` or `⌘ K` to load the local index on demand.

The builder checks examples against tracked contracts and extracts the Hence snippet from [ExactOut.hence](../examples/auto/curves/ExactOut.hence). After changing it, run the verification commands in the [Balancer guide](../docs/amm.md#exactout-in-hence).

Run `python3 website/gas.py` to check the tables against recorded receipts. After refreshing the [benchmarks](../docs/gas.md), run `python3 website/gas.py --write` and review the totals, labels and copy before committing. The builder checks all eight workloads on every build. The landing table uses the same pool data as the guide.
