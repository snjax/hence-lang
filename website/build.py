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
from textwrap import dedent, indent
from urllib.parse import quote, unquote, urlsplit

from markdown_it import MarkdownIt

if __package__:
    from .gas import checked_tables
else:
    from gas import checked_tables

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = ROOT / "dist/site"
MD = MarkdownIt("commonmark", {"html": False}).enable(["table", "strikethrough"])
SECTIONS = {
    "Start here": {"docs/index.md": "First contract", "docs/language.md": "Language guide",
                   "docs/core-language.md": "Core language (beta)",
                   "docs/cli.md": "CLI commands", "docs/troubleshooting.md": "Troubleshooting",
                   "docs/development.md": "Development workflow"},
    "Examples": {"docs/transfers.md": "Token transfers", "docs/pool.md": "AMM invariants",
                 "docs/no-arbitrage.md": "No-arbitrage proof",
                 "docs/amm.md": "Balancer and Bunny", "docs/incidents.md": "DeFi incidents",
                 "docs/fixed.md": "Calling a token",
                 "docs/flash-policy.md": "Flash loans"},
    "Verification": {"docs/reentrancy-guide.md": "Reentrancy", "docs/network.md": "Linked contracts",
                     "docs/verification.md": "Proof coverage", "docs/conformance.md": "Bytecode conformance",
                     "docs/gas.md": "Gas benchmarks"},
    "Release": {"docs/alpha.md": "Alpha release", "docs/status.md": "Supported profiles",
                "docs/beta.md": "Moving to the beta", "docs/pair-brief.md": "Brief for independent authors",
                "docs/trust.md": "Trust assumptions"},
}
ANCHOR = re.compile(r'<a (?:id|name)="([\w-]+)"></a>')
LAYOUT = (HERE / "layout.html").read_text()
DOCS_ONLY = re.compile(r"<!-- docs -->(.*?)<!-- /docs -->", re.S)
DOC_LAYOUT = DOCS_ONLY.sub(r"\1", LAYOUT)
HOME_LAYOUT = DOCS_ONLY.sub("", LAYOUT)


def fill(template, **values):
    return re.sub(r"@@([A-Z]+)@@", lambda m: values[m[1]], template)


def route(file):
    p = Path(file).with_suffix("")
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


def check_examples(docs):
    # Complete contracts and indented excerpts both come from runnable sources.
    examples = {
        "index": ["auto/Allocation.hence", "core/properties/Allocation.hence"],
        "language": ["auto/Guardian.hence", "auto/curves/ExactOut.hence", "auto/curves/Redemption.hence",
                     "pools/projects/FullStable.hence"],
        "transfers": ["auto/FixedUnits.hence", "auto/SplitPay.hence", "fixed/Token.lean"],
        "pool": ["auto/curves/Join.hence", "auto/curves/ProductBand.hence"],
        "no-arbitrage": ["pools/NoArbitrage.lean", "pools/projects/FullStable.hence"],
        "amm": ["auto/curves/ExactOut.hence"],
        "incidents": ["auto/incidents/" + name + ".hence"
                      for name in ("Solvency", "ShareBurn", "Ballot", "Exercise")],
        "fixed": ["fixed/Collection.lean"],
        "network": ["fixed/PublishBatch.lean"],
        "flash-policy": ["flash/FullFlash.hence"],
        "reentrancy-guide": ["fixed/PublishPair.lean"],
    }
    for name, sources in examples.items():
        doc = docs[f"docs/{name}.md"]
        blocks = [t.content.strip() for t in doc.tokens if t.type == "fence" and t.info in {"hence", "lean"}]
        matched = set()
        for src in sources:
            code = (ROOT/"examples"/src).read_text()
            excerpts = {block for block in blocks if any(
                indent(block, " " * depth) in code for depth in (0, 2, 4))}
            if not excerpts:
                raise ValueError(f"Update the example from {src} in {doc.file}")
            matched.update(excerpts)
        if name == "no-arbitrage" and set(blocks) != matched:
            raise ValueError(f"Unmatched pricing or theorem excerpt in {doc.file}")


def share_burn_example(docs):
    source = (ROOT/"examples/auto/incidents/ShareBurn.hence").read_text()
    snippet = dedent(source[source.index("  external quote"):source.index("  external view")]).strip()
    if not any(t.type == "fence" and t.info == "hence" and t.content.strip() == snippet
               for t in docs["docs/incidents.md"].tokens):
        raise ValueError("Update the example in docs/incidents.md to match ShareBurn.hence")
    # Show the two rules verbatim. The linked guide retains arguments and guards.
    rules = dedent(snippet.split("{", 1)[1].rsplit("}", 1)[0]).strip()
    # Allow line breaks after the keyword and before the comparison, never inside a product.
    lines = []
    for rule in rules.splitlines():
        parts = re.split(r"(?<=invariant) | (?=>= )", rule)
        marks = " ".join(f"<mark>{highlight(part)}</mark>" for part in parts)
        lines.append(f"<span>{marks}</span>")
    return "\n".join(lines)


def highlight(snippet):
    code = re.sub(r"\b(external|view|uint256|UInt|bool|where|(?:min|max)(?=\s*\?)|nondecreasing|require|let|contract|curve|transition|invariant|state|constructor|entity|event|emit|error|else|return|address|indexed|const|if|true|do|update|interface)\b",
                  r"<b>\1</b>", escape(snippet))
    return code.replace("?", "<strong>?</strong>")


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
        if file == "docs/gas.md":
            source = re.sub(r"^<!-- (pool|token|book|performance|matrix|images|end) -->$", "", source, flags=re.M)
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
        if t.type != "fence" or t.info not in {"hence", "lean"}:
            continue
        t.type = "html_block"
        t.content = f'<pre><code class="language-{t.info}">{highlight(t.content.rstrip())}</code></pre>\n'
    content = MD.renderer.render(doc.tokens, MD.options, {})
    content = content.replace("<table>", '<div class="scroll-table" tabindex="0"><table>').replace("</table>", "</table></div>")
    if doc.file == "docs/gas.md":
        content = content.replace('<table>', '<table class="receipts">', 3)
        content = content.replace('<table>', '<table class="receipts builds">')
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
    if docs["docs/alpha.md"].title != f"Hence {version}":
        raise ValueError("Update docs/alpha.md for the release in package.json")
    check_examples(docs)
    order = list(docs)
    urls, search = [], []
    shutil.copytree(HERE/"assets", out/"assets")

    def write(path, title, description, body, kind):
        prefix = "../" * path.count("/") or "./"
        canonical = base + quote(path)
        urls.append(canonical)
        repo_link = f'<a class="repo" href="{repo}">GitHub ↗</a>' if repo else ""
        desc = description if len(description) <= 165 else description[:162].rsplit(" ",1)[0] + "…"
        html = fill(DOC_LAYOUT if path else HOME_LAYOUT, ROOT=prefix,
                    TITLE=escape(title), DESCRIPTION=escape(desc),
                    URL=escape(canonical), BASE=escape(base), BODY=body, KIND=kind, REPO=repo_link,
                    THEME="#ffffff" if path else "#182fbd", VERSION=escape(version),
                    ACTIVE=' aria-current="page"' if path else "")
        folder = out / path
        folder.mkdir(parents=True, exist_ok=True)
        (folder/"index.html").write_text(html)

    gas = checked_tables()
    landing = fill((HERE/"home.html").read_text(), BURN=share_burn_example(docs),
                   CHART=(HERE/"withdrawal.svg").read_text(),
                   GAS=MD.render(gas["home"]), SAVING=gas["saving"])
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
    (out/"search.json").write_text(json.dumps(search, ensure_ascii=False, separators=(",",":")))
    (out/"sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"<url><loc>{escape(u)}</loc></url>\n" for u in urls) + "</urlset>\n")
    (out/"robots.txt").write_text("User-agent: *\nAllow: /\nSitemap: " + base + "sitemap.xml\n")
    (out/".nojekyll").touch()
    print(f"{len(urls)} pages, {len(search)} indexed sections at {base}")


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
