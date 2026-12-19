"""Static HTML, local search index and crawler metadata. No client-side router."""
import argparse
import json
import posixpath
import re
import shutil
import subprocess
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
    "Начало работы": {"docs/index.md": "Первые шаги", "docs/language.md": "Язык Hence",
                      "docs/amm.md": "Инвариант AMM", "scripts/hence.md": "Справочник CLI"},
    "Гарантии": {"docs/conformance.md": "Байткод и спецификация", "docs/reentrancy.md": "Повторный вход",
                 "docs/flash-policy.md": "Мгновенные займы", "docs/network.md": "Группа контрактов",
                 "docs/trust.md": "Границы доверия"},
    "Разработка": {"docs/development.md": "Протокол разработки", "docs/status.md": "Охват и газ",
                   "docs/alpha.md": "Сборка альфы", "ARCHITECTURE.md": "Архитектура"},
    "Примеры": {"examples/auto/README.md": "Auto", "examples/fixed/README.md": "Fixed",
                "examples/historical/Exchange.md": "Uniswap V1", "examples/historical/ThreePool.md": "Curve 3pool"},
}
ANCHOR = re.compile(r'<a (?:id|name)="([\w-]+)"></a>')
LAYOUT = (HERE / "layout.html").read_text()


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


def product_example(docs):
    source = (ROOT/"examples/auto/curves/ProductBand.hence").read_text()
    snippet = dedent(source[source.index("  invariant k <="):source.index("  external view")]).strip()
    if not any(t.type == "fence" and t.info == "hence" and t.content.strip() == snippet
               for t in docs["docs/amm.md"].tokens):
        raise ValueError("Update the example in docs/amm.md to match ProductBand.hence")
    code = re.sub(r"\b(invariant|external|Nat|require)\b", r"<b>\1</b>", escape(snippet))
    return code.replace("?", "<strong>?</strong>")


class Document:
    def __init__(self, file):
        self.file = file
        self.path = route(file)
        self.tokens = MD.parse((ROOT/file).read_text())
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


def load_docs(files):
    docs = {}
    queue = [f for values in SECTIONS.values() for f in values]
    queue += sorted(f for f in files if f.startswith(("docs/", "examples/", "scripts/", "bench/", "experiment/"))
                    and f.endswith(".md") and Path(f).name != "LICENSE.md")
    while queue:
        f = queue.pop(0)
        if f in docs:
            continue
        if f not in files:
            raise ValueError(f"Missing Markdown page {f}")
        doc = docs[f] = Document(f)
        queue.extend(t for _, t, _ in doc.links if t.endswith(".md") and t not in docs)
    if len({doc.path for doc in docs.values()}) != len(docs):
        raise ValueError("Conflicting output routes")
    return docs


def navigation(docs):
    sections = {k:v.copy() for k,v in SECTIONS.items()}
    known = set().union(*sections.values())
    for f in sorted(docs.keys() - known):
        group = {"docs": "Разработка", "examples": "Другие примеры", "bench": "Измерения",
                 "experiment": "Эксперименты"}.get(f.split("/")[0], "Материалы")
        sections.setdefault(group, {})[f] = docs[f].title
    return sections


def sidebar(sections, current, prefix):
    lines = []
    for group, pages in sections.items():
        links = []
        for f, title in pages.items():
            here = ' aria-current="page"' if current == f else ''
            links.append(f'<a href="{prefix}{quote(route(f))}"{here}>{escape(title)}</a>')
        if group in SECTIONS:
            lines.append(f'<h3>{group}</h3>' + "".join(links))
        else:
            opened = " open" if current in pages else ""
            lines.append(f'<details{opened}><summary>{group}</summary>{"".join(links)}</details>')
    return "".join(lines)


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
        if target in docs:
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
    content = MD.renderer.render(doc.tokens, MD.options, {})
    content = content.replace("<table>", '<div class="scroll-table" tabindex="0"><table>').replace("</table>", "</table></div>")
    if not any(t.tag == "h1" for t in doc.tokens):
        content = "<h1>" + escape(doc.title) + "</h1>" + content
    return content


def build(out, base, repo, revision):
    files = tracked()
    files.update(str(f.relative_to(ROOT)) for f in (ROOT/"docs").rglob("*.md")
                 if f.resolve() == f and not any(x.startswith(".") for x in f.relative_to(ROOT).parts))
    docs = load_docs(files)
    sections = navigation(docs)
    order = [f for pages in sections.values() for f in pages]
    urls, search = [], []
    shutil.copytree(HERE/"assets", out/"assets")

    def write(path, title, description, body, kind, lang="ru"):
        prefix = "../" * path.count("/") or "./"
        canonical = base + quote(path)
        urls.append(canonical)
        repo_link = f'<a class="repo" href="{repo}">GitHub ↗</a>' if repo else ""
        desc = description if len(description) <= 165 else description[:162].rsplit(" ",1)[0] + "…"
        html = fill(LAYOUT, ROOT=prefix, TITLE=escape(title), DESCRIPTION=escape(desc), LANG=lang,
                    URL=escape(canonical), BASE=escape(base), BODY=body, KIND=kind, REPO=repo_link,
                    LOCALE="ru_RU" if lang == "ru" else "en_US",
                    ACTIVE=' aria-current="page"' if path else "",
                    MENU='<button id="menu" aria-expanded="false" aria-controls="sidebar">Разделы</button>' if path else "")
        folder = out / path
        folder.mkdir(parents=True, exist_ok=True)
        (folder/"index.html").write_text(html)

    landing = fill((HERE/"home.html").read_text(), PRODUCT=product_example(docs))
    write("", "Hence — смарт-контракты с доказательством",
          "Декларативный язык для EVM. Задайте состояния и инварианты, соберите байткод и проверьте его в Lean. Пример с AMM, сравнение с Solidity и документация.",
          landing, "home")
    for i, f in enumerate(order):
        d = docs[f]
        prefix = "../" * d.path.count("/")
        lang = "ru" if re.search("[А-Яа-я]", d.title + d.description) else "en"
        left = sidebar(sections, f, prefix)
        right = "".join(f'<a href="#{anchor}" class="{tag}">{escape(s)}</a>' for anchor,s,tag in d.toc)
        content = render(d, docs, files, out, repo, revision, prefix)
        nav = "".join(f'<a href="{prefix}{quote(docs[order[j]].path)}"><small>{label}</small>{escape(docs[order[j]].title)}</a>'
                      for j, label in ((i-1,"← Назад"),(i+1,"Дальше →")) if 0 <= j < len(order))
        edit = f'<a class="source" href="{repo}/blob/{revision}/{quote(f)}">Markdown ↗</a>' if repo else ""
        body = f'''<main class="docs container" id="main">
        <nav id="sidebar" aria-label="Документация">{left}</nav>
        <article lang="{lang}">{content}{edit}<nav class="next">{nav}</nav></article>
        <aside>{'<h3>На странице</h3>' if right else ''}{right}</aside></main>'''
        write(d.path, d.title+" · Hence", d.description, body, "manual", lang)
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
        build(candidate, args.base_url.rstrip("/")+"/", args.repository, args.revision)
        if OUTPUT.exists():
            shutil.rmtree(OUTPUT)
        candidate.rename(OUTPUT)


if __name__ == "__main__":
    main()
