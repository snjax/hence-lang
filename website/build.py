"""Static HTML, local search index and crawler metadata. No client-side router."""
import argparse
import hashlib
import json
import posixpath
import re
import shutil
import subprocess
import tarfile
import tempfile
from html import escape
from pathlib import Path
from textwrap import dedent
from urllib.parse import quote, unquote, urlsplit

from markdown_it import MarkdownIt

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = ROOT / "dist/site"
MD = MarkdownIt("commonmark", {"html": False}).enable(["table", "strikethrough"])
SECTIONS = {
    "Start here": {"docs/index.md": "First contract", "docs/tour.md": "A tour", "docs/from-solidity.md": "From Solidity"},
    "Writing specifications": {
        "docs/specifications.md": "Good specifications", "docs/patterns.md": "Patterns", "docs/patterns/tokens.md": "Tokens",
        "docs/patterns/auctions.md": "Auctions and orders", "docs/patterns/vaults.md": "Money that grows",
        "docs/patterns/pools.md": "A pool", "docs/patterns/oracles.md": "Prices",
        "docs/little-gas.md": "Little gas"},
    "Language reference": {
        "docs/reference/index.md": "Overview and words", "docs/reference/source.md": "Source files",
        "docs/reference/types.md": "Types", "docs/reference/expressions.md": "Expressions",
        "docs/reference/state.md": "Contracts and state", "docs/reference/invariants.md": "Invariants",
        "docs/reference/methods.md": "Methods", "docs/reference/unknowns.md": "Unknown values",
        "docs/reference/calls.md": "Calls to other contracts",
        "docs/reference/abi.md": "ABI", "docs/reference/reverts.md": "When a call reverts",
        "docs/reference/upgrades.md": "Upgrades",
        "docs/limits.md": "Limits", "docs/words.md": "Index of words"},
    "Checking a specification": {"docs/checking/index.md": "Overview", "docs/checking/properties.md": "Properties", "docs/checking/theorems.md": "Theorems",
                                 "docs/existing-code.md": "Existing contracts"},
    "Tools": {"docs/cli.md": "Commands", "docs/after-verified.md": "After Verified", "docs/messages.md": "Messages", "docs/troubleshooting.md": "Troubleshooting", "docs/gas.md": "Gas"},
    "Examples": {"docs/incidents.md": "DeFi incidents",
                 "docs/amm.md": "Balancer and Bunny"},
    "The beta": {"docs/beta.md": "State of the beta", "BETA.4.md": "Release notes and limits", "BETA.3.md": "Beta.3", "BETA.2.md": "Beta.2", "BETA.1.md": "Beta.1", "docs/trust.md": "What you have to trust",
                 "docs/pair-brief.md": "Brief for independent authors"},
}
# Pages for those who work on Hence itself.
UNLISTED = {"docs/pair-round.md"}
# The release notes stand in the root of the repository and at a short address on the site.
NOTES = {"BETA.4.md": "docs/release-notes/", "BETA.3.md": "docs/beta-3-notes/", "BETA.2.md": "docs/beta-2-notes/", "BETA.1.md": "docs/beta-1-notes/"}
# Short pages at addresses that an earlier guide had: website/moved/NAME.md stands at docs/NAME/.
MOVED = "website/moved/"
ALPHA = "https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3"
ANCHOR = re.compile(r'<a (?:id|name)="([\w-]+)"></a>')
LAYOUT = (HERE / "layout.html").read_text()
DOCS_ONLY = re.compile(r"<!-- docs -->(.*?)<!-- /docs -->", re.S)
DOC_LAYOUT = DOCS_ONLY.sub(r"\1", LAYOUT)
HOME_LAYOUT = DOCS_ONLY.sub("", LAYOUT)


def fill(template, **values):
    return re.sub(r"@@([A-Z]+)@@", lambda m: values[m[1]], template)


def route(file):
    p = Path(file).with_suffix("")
    if file in NOTES:
        return NOTES[file]
    if file.startswith(MOVED):
        return f"docs/{p.name}/"
    if p.parts[0] == "docs":
        return ("docs/" if file == "docs/index.md" else
                (str(p.parent) if p.name == "index" else str(p)) + "/")
    return "docs/ref/" + str(p) + "/"


def slug(text):
    return re.sub(r"[^\w\s-]", "", text.lower()).strip().replace(" ", "-") or "section"


def plain(token):
    chunks = (" " if c.type in ("softbreak", "hardbreak") else c.content
              for c in token.children or [] if c.type in ("code_inline", "text", "softbreak", "hardbreak", "image"))
    return " ".join("".join(chunks).split())


def tracked():
    # Only share source files listed in the checkout or the release manifest.
    if not (ROOT/".git").exists() and (ROOT/"alpha.json").is_file():
        names = json.loads((ROOT/"alpha.json").read_text())["files"]
    else:
        raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        names = raw.decode().split("\0")
    return {f for f in names if f and not Path(f).is_absolute() and ".." not in Path(f).parts
            and (ROOT/f).resolve() == ROOT/f and (ROOT/f).is_file()}


def gas_table(docs):
    """The rows of the token, as the guide shows them, without the last column."""
    lines = (ROOT/"docs/gas.md").read_text().splitlines()
    head = next(i for i, line in enumerate(lines) if line.startswith("| History |"))
    rows = [*lines[head:head + 2], *(x.replace("Token, d", "D").replace("Token, ", "") for x in lines if x.startswith("| Token, "))]
    return "\n".join(x.rstrip("|").rpartition("|")[0] + "|" for x in rows) + "\n"


def share_burn_example(docs):
    source = (ROOT/"examples/auto/incidents/ShareBurn.hence").read_text()
    snippet = dedent(source[source.index("  external quote"):source.index("  external view")]).strip()
    if not any(t.type == "fence" and language(t) == "hence" and t.content.strip() == snippet
               for t in docs["docs/incidents.md"].tokens):
        raise ValueError("Update the example in docs/incidents.md to match ShareBurn.hence")
    # Show the rule verbatim. The linked guide retains arguments and guards.
    rules = dedent(snippet.split("{", 1)[1].rsplit("}", 1)[0]).strip()
    # Keep each product intact. A narrow column can wrap on either side of the comparison.
    lines = []
    for rule in rules.splitlines():
        parts = re.split(r"(?<=\? \{) | (?=>= )|(?<=>=) ", rule)
        marks = " ".join(f"<mark>{highlight(part)}</mark>" for part in parts)
        lines.append(f"<span>{marks}</span>")
    return "\n".join(lines)


def language(fence):
    """The first word behind the marks. The others tell scripts/test_core_docs.py how to check the example."""
    return fence.info.partition(" ")[0]


def reserved():
    """The reserved words of the language, from its grammar."""
    rule = re.search(r"^reserved +=(.*?) \.$", (ROOT/"docs/reference/hence.ebnf").read_text(), re.M | re.S)
    return set(re.findall(r'"(\w+)"', rule[1]))


# Words that are free as names, but have a meaning where the pages show them. The last ones are of Solidity.
HENCE = reserved() | set("""UInt address bool uint256 bytes32 String property extends using nondecreasing sum pay emit paid
                            do update mapping""".split())
LEAN = set("import open theorem example by forall fun let have show refute hence_import def".split())
TOKEN = re.compile(r'(?P<comment>//.*|/--[\s\S]*?-/)|(?P<text>"[^"\n]*")|(?P<word>[A-Za-z_]\w*)|(?P<unknown>\?)|[\s\S]')


def highlight(snippet, words=HENCE):
    def one(m):
        shown = escape(m[0])
        if m["comment"]:
            return f"<i>{shown}</i>"
        if m["unknown"]:
            return "<strong>?</strong>"
        chosen = m["word"] in {"min", "max"} and words is HENCE and re.match(r"\s*\?", snippet[m.end():])
        return f"<b>{shown}</b>" if m["word"] in words or chosen else shown
    return TOKEN.sub(one, snippet)


def changes(snippet):
    """Lines that go and lines that come."""
    tags = {"-": "del", "+": "ins"}
    return "".join(f"<{tag}>{highlight(line)}</{tag}>" for line in snippet.split("\n") for tag in [tags.get(line[:1], "span")])


class Document:
    def __init__(self, file, cli_url=None):
        self.file = file
        self.path = route(file)
        source = (ROOT/file).read_text()
        if file == "docs/index.md":
            before, install = source.split("<!-- npm-install -->\n")
            install, after = install.split("<!-- /npm-install -->")
            if cli_url:
                install = (f"Install the [npm package]({cli_url}) directly from this site "
                           f"([SHA-256]({cli_url}.sha256)).\n\n"
                           f"```sh\nnpm install --global '{cli_url}'\n```\n")
            source = before + install + after
        # The marks between which bench/core_packages.py writes. HTML in the text would be shown as it is.
        source = re.sub(r"<!-- /?gas-table -->\n", "", source)
        # What an example needs for its check, see scripts/test_core_docs.py.
        source = re.sub(r"^[ \t]*<!-- (?:around:|sh:|case:|in one folder:|hence ).*?-->\n", "", source, flags=re.M | re.S)
        if note := re.search(r"<!--[^\n]*", source):
            raise ValueError(f"The site would show this comment of {file} to every reader: {note[0]}")
        self.tokens = MD.parse(source)
        self.ids, self.toc, self.links, self.parts = set(), [], [], []
        self.title = self.description = ""
        heading = anchor = ""
        for i, t in enumerate(self.tokens):
            if t.type == "heading_open":
                heading = plain(self.tokens[i+1])
                base = anchor = slug(heading)
                seq = 0
                while anchor in self.ids:
                    seq += 1
                    anchor = f"{base}-{seq}"
                self.ids.add(anchor)
                t.attrSet("id", anchor)
                if t.tag == "h1" and not self.title:
                    self.title = heading
                elif t.tag in ("h2", "h3"):
                    self.toc.append((anchor, heading, t.tag))
                self.parts.append([anchor, heading, []])
            if t.type == "inline":
                a = ANCHOR.fullmatch(t.content)
                if a:
                    self.ids.add(a[1])
                    self.tokens[i-1].attrSet("id", a[1])
                    t.children = []
                    continue
                text = plain(t)
                if text and self.tokens[i-1].type == "paragraph_open" and not self.description:
                    self.description = text
                if self.parts and self.tokens[i-1].type != "heading_open":
                    self.parts[-1][2].append(text)
                for c in t.children or []:
                    if c.type != "link_open":
                        continue
                    u = urlsplit(c.attrGet("href"))
                    if u.scheme in ("https", "http", "mailto"):
                        continue
                    if u.scheme or u.netloc or u.path.startswith("/"):
                        raise ValueError(f"Unsupported URL {u} in {file}")
                    target = posixpath.normpath(posixpath.join(str(Path(file).parent), unquote(u.path))) if u.path else file
                    self.links.append((c, target, unquote(u.fragment)))
            if t.type == "fence" and self.parts:
                self.parts[-1][2].append(t.content)
        if len(self.toc) > 80:      # a list as long as that of the messages shows nobody the way
            self.toc = [row for row in self.toc if row[2] == "h2"]
        self.title = self.title or file
        self.description = self.description or self.title


def load_docs(files, cli_url=None):
    # An explicit reader's guide. Repository notes are sources, never search results.
    docs = {}
    for group in SECTIONS.values():
        for f in group:
            if f not in files or f in docs:
                raise ValueError(f"Missing or duplicate Markdown page {f}")
            docs[f] = Document(f, cli_url)
    if lost := sorted(f for f in files if f.startswith("docs/") and f.endswith(".md") and f not in docs and f not in UNLISTED):
        raise ValueError(f"No section of the site has {', '.join(lost)}")
    if len({doc.path for doc in docs.values()}) != len(docs):
        raise ValueError("Conflicting output routes")
    return docs


def sidebar(sections, current, prefix):
    lines = []
    for group, pages in sections.items():
        links = []
        for f, title in pages.items():
            here = ' aria-current="page"' if current == f else ''
            links.append(f'<a href="{prefix}{quote(route(f))}"{here}>{escape(title)}</a>')
        lines.append(f'<h3>{group}</h3>' + "".join(links))
    return "".join(lines)


def source_archive(out, files):
    name = "hence-source.tar.gz"
    if (ROOT/".git").exists():
        subprocess.run(["git", "archive", "--prefix=hence/", "--format=tar.gz",
                        "-o", out / name, "HEAD"], cwd=ROOT, check=True)
    else:
        with tarfile.open(out / name, "w:gz") as tar:
            for f in sorted(files | {"alpha.json"}):
                tar.add(ROOT/f, "hence/" + f, recursive=False)
    return name


def local_source(out, files, target):
    # Offline preview without a remote. Render source as inert plain text.
    dest = "source/" + target + ".txt"
    p = out/dest
    if p.exists():
        return dest
    p.parent.mkdir(parents=True, exist_ok=True)
    if target in files:
        shutil.copyfile(ROOT/target, p)
    else:
        p.write_text("\n".join(sorted(f for f in files if f.startswith(target + "/"))))
    return dest


def render(doc, docs, files, out, repo, revision, prefix):
    for c, target, fragment in doc.links:
        if target == ".":
            href = (f"{repo}/archive/{revision}.tar.gz" if repo
                    else prefix + source_archive(out, files))
        elif target in docs:
            if fragment and fragment not in docs[target].ids:
                raise ValueError(f"{doc.file} links to missing {target}#{fragment}")
            href = prefix + quote(docs[target].path) if target != doc.file or not fragment else ""
        else:
            if target not in files and not any(f.startswith(target + "/") for f in files):
                raise ValueError(f"{doc.file} links outside tracked files: {target}")
            if repo:
                kind = "blob" if target in files else "tree"
                href = f"{repo}/{kind}/{revision}/{quote(target)}"
            else:
                href = prefix + quote(local_source(out, files, target))
                fragment = ""
        c.attrSet("href", href + ("#" + quote(fragment) if fragment else ""))
    for t in doc.tokens:
        if t.type != "fence":
            continue
        t.info = language(t)
        if t.info not in {"hence", "lean", "diff"}:
            continue
        t.type = "html_block"
        source = t.content.rstrip()
        code = changes(source) if t.info == "diff" else highlight(source, LEAN if t.info == "lean" else HENCE)
        t.content = f'<pre><code class="language-{t.info}">{code}</code></pre>\n'
    content = MD.renderer.render(doc.tokens, MD.options, {})
    content = content.replace("<table>", '<div class="scroll-table" tabindex="0"><table>').replace("</table>", "</table></div>")
    if doc.file == "docs/gas.md":
        content = content.replace('<table>', '<table class="receipts">', 1)
    if not any(t.tag == "h1" for t in doc.tokens):
        content = "<h1>" + escape(doc.title) + "</h1>" + content
    return content


def build(out, base, repo, revision, with_cli=False):
    files = tracked()
    version = json.loads((ROOT/"package.json").read_text())["version"]
    cli_url = None
    if with_cli:
        name = f"hence-lang-cli-{version}.tgz"
        package = ROOT/"dist"/name
        with package.open("rb") as archive:
            digest = hashlib.file_digest(archive, "sha256").hexdigest()
        dest = out/"downloads"/digest[:16]/name
        dest.parent.mkdir(parents=True)
        shutil.copyfile(package, dest)
        dest.with_suffix(".tgz.sha256").write_text(f"{digest}  {name}\n")
        cli_url = base + dest.relative_to(out).as_posix()
    docs = load_docs(files, cli_url)
    order = list(docs)
    licence = "".join(f' <a href="{repo}/blob/{revision}/{f}">{text}</a>.' if repo else f" {text}." for f, text in (
        ("LICENSE", "MIT licence"), ("design/third-party.md", "Files of Curve, Uniswap and others keep their own terms")))
    urls, search = [], []
    shutil.copytree(HERE/"assets", out/"assets")

    def write(path, title, description, body, kind, listed=True):
        prefix = base if path == "404.html" else "../" * path.count("/") or "./"
        canonical = base + quote(path)
        if listed:
            urls.append(canonical)
        repo_link = f'<a class="repo" href="{repo}">GitHub ↗</a>' if repo else ""
        desc = description if len(description) <= 165 else description[:162].rsplit(" ",1)[0] + "…"
        html = fill(DOC_LAYOUT if path else HOME_LAYOUT, ROOT=prefix,
                    TITLE=escape(title), DESCRIPTION=escape(desc),
                    URL=escape(canonical), BASE=escape(base), BODY=body, KIND=kind, REPO=repo_link,
                    ROBOTS="index,follow,max-image-preview:large" if listed else "noindex,follow",
                    THEME="#ffffff" if path else "#182fbd", VERSION=escape(version), LICENCE=licence,
                    ACTIVE=' aria-current="page"' if path else "")
        file = out / path if path == "404.html" else out / path / "index.html"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(html)

    landing = fill((HERE/"home.html").read_text(), BURN=share_burn_example(docs),
                   CHART=(HERE/"withdrawal.svg").read_text(),
                   GAS=MD.render(gas_table(docs)))
    write("", "Hence — A declarative language for verified EVM contracts",
          "Specify a smart contract in Hence. Prove economic properties in Lean before compiling, then verify the EVM bytecode against the same specification.",
          landing, "home")
    for i, f in enumerate(order):
        d = docs[f]
        prefix = "../" * d.path.count("/")
        left = sidebar(SECTIONS, f, prefix)
        right = "".join(f'<a href="#{anchor}" class="{tag}">{escape(s)}</a>' for anchor,s,tag in d.toc)
        content = render(d, docs, files, out, repo, revision, prefix)
        nav = "".join(f'<a href="{prefix}{quote(docs[order[j]].path)}"><small>{label}</small>{escape(docs[order[j]].title)}</a>'
                      for j, label in ((i-1,"← Previous"),(i+1,"Next →")) if 0 <= j < len(order))
        edit = f'<a class="source" href="{repo}/blob/{revision}/{quote(f)}">Markdown ↗</a>' if repo else ""
        body = f'''<main class="docs container" id="main">
        <nav id="sidebar" aria-label="Documentation">{left}</nav>
        <article>{content}{edit}<nav class="next">{nav}</nav></article>
        <aside>{'<h3>On this page</h3>' if right else ''}{right}</aside></main>'''
        write(d.path, d.title+" · Hence", d.description, body, "manual")
        for anchor, label, parts in d.parts:
            search.append([quote(d.path)+"#"+quote(anchor), d.title, label, " ".join(" ".join(parts).split())])
    moved = [Document(f) for f in sorted(files) if f.startswith(MOVED)]
    for d in moved:
        if (out/d.path).exists() or not any(target in docs for _, target, _ in d.links):
            raise ValueError(f"{d.file} hides a page of the guide or leads to none")
        prefix = "../" * d.path.count("/")
        body = f'''<main class="docs container" id="main">
        <nav id="sidebar" aria-label="Documentation">{sidebar(SECTIONS, d.file, prefix)}</nav>
        <article>{render(d, docs, files, out, repo, revision, prefix)}</article></main>'''
        # Neither search engines nor the search of the site shall offer these pages.
        write(d.path, d.title+" · Hence", d.description, body, "manual", listed=False)
    # GitHub Pages shows this page for every address that is missing, at any depth. So its links name the whole site.
    absent = f'''<main class="docs container" id="main"><nav id="sidebar" aria-label="Documentation">{sidebar(SECTIONS, None, base)}</nav>
        <article><h1>There is no page here</h1><p>The address is wrong, or the page belonged to an older version.</p>
        <ul><li><a href="{base}docs/#install-hence">Install the current version</a></li><li><a href="{base}docs/">Read the guide</a></li>
        <li><a href="{ALPHA}">Download alpha.3</a>, which is not supported any more, from its release page</li></ul></article></main>'''
    write("404.html", "No such page · Hence", "This address leads nowhere. The current version and the guide are on this site.", absent, "manual", listed=False)
    (out/"search.json").write_text(json.dumps(search, ensure_ascii=False, separators=(",",":")))
    (out/"sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"<url><loc>{escape(u)}</loc></url>\n" for u in urls) + "</urlset>\n")
    (out/"robots.txt").write_text("User-agent: *\nAllow: /\nSitemap: " + base + "sitemap.xml\n")
    (out/".nojekyll").touch()
    print(f"{len(urls)} pages, {len(moved)} short ones at old addresses, {len(search)} indexed sections at {base}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-url", default="http://localhost:8000/")
    parser.add_argument("--with-cli", action="store_true", help="include the npm archive built by npm run bundle")
    parser.add_argument("--repository", default="", help="https://github.com/owner/repo")
    parser.add_argument("--revision", default="main")
    args = parser.parse_args()
    url = urlsplit(args.base_url)
    if url.scheme not in ("http","https") or not url.netloc or url.query or url.fragment:
        parser.error("Expected an absolute site URL without query or fragment")
    if args.repository and not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", args.repository):
        parser.error("Expected a GitHub repository URL")
    if not re.fullmatch(r"[\w.-]+", args.revision):
        parser.error("Expected a commit or simple branch name")
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUTPUT.parent) as tmp:
        candidate = Path(tmp)/"site"
        build(candidate, args.base_url.rstrip("/")+"/", args.repository, args.revision, args.with_cli)
        if OUTPUT.exists():
            shutil.rmtree(OUTPUT)
        candidate.rename(OUTPUT)


if __name__ == "__main__":
    main()
