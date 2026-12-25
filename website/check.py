"""Check the generated static site, including URL resolution under a repository prefix."""
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urljoin, urlsplit
import json
import re
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "dist/site"


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.links, self.ids, self.meta = [], set(), {}
        self.title = self.canonical = ""
        self.in_title = False
        self.releases = []
        self.in_release = False
        self.lang = None
        self.dialog = self.search = False
        self.tags = []
        source = path.read_text()
        if re.search("[А-Яа-яЁё]", source):
            raise ValueError(f"Untranslated text in {path}")
        self.feed(source)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        a = dict(attrs)
        if tag == "html":
            self.lang = a.get("lang")
        if tag == "dialog":
            self.dialog = True
        if tag == "input" and a.get("type") == "search":
            self.search = True
        if tag == "title" and not self.title:
            self.in_title = True
        if tag == "a" and "tag" in a.get("class", "").split():
            self.in_release = True
            self.releases.append((a.get("href", ""), ""))
        if tag == "meta":
            self.meta[a.get("name") or a.get("property")] = a.get("content")
        if tag == "link" and a.get("rel") == "canonical":
            self.canonical = a["href"]
        if "id" in a:
            if a["id"] in self.ids:
                raise ValueError(f"Duplicate id '{a['id']}' in {self.path}")
            self.ids.add(a["id"])
        for attr in ("src", "href"):
            if attr in a:
                self.links.append(a[attr])

    def handle_endtag(self, tag):
        if tag == "title":
            self.in_title = False
        if tag == "a":
            self.in_release = False

    def handle_data(self, data):
        if self.in_title:
            self.title += data.strip()
        if self.in_release:
            href, label = self.releases[-1]
            self.releases[-1] = (href, label + data)


def check():
    pages = {str(f.relative_to(SITE))[:-len("index.html")]: Page(f) for f in SITE.rglob("index.html")}
    home = pages[""].tags
    if any(tag in home for tag in ("script", "input", "button", "dialog", "iframe", "form")):
        raise ValueError("The landing page must be static")
    if home.count("pre") != 2 or home.count("table") != 1:
        raise ValueError("Expected the two code samples and the gas table on the landing page")
    base = pages[""].canonical
    if urlsplit(base).scheme not in ("https", "http") or not base.endswith("/"):
        raise ValueError(f"Invalid base URL {base}")
    moved = {f"docs/{f.stem}/" for f in (ROOT/"website/moved").glob("*.md")}
    if moved != {route for route, page in pages.items() if page.meta.get("robots") == "noindex,follow"}:
        raise ValueError("Only the pages at old addresses must be closed to search engines")
    urls = [loc.text for loc in ET.parse(SITE/"sitemap.xml").iterfind(".//{*}loc")]
    if sorted(urls) != sorted(base + quote(route) for route in pages.keys() - moved):
        raise ValueError("Sitemap differs from published HTML")
    if f"Sitemap: {base}sitemap.xml" not in (SITE/"robots.txt").read_text().splitlines():
        raise ValueError("Missing robots.txt sitemap reference")

    def link(route, ref):
        url = urljoin(base + quote(route), ref)
        parts = urlsplit(url)
        if not url.startswith(base):
            if not urlsplit(ref).netloc and parts.scheme != "mailto":
                raise ValueError(f"Link leaves deployment prefix: {route} -> {ref}")
            return
        path = unquote(parts.path[len(urlsplit(base).path):])
        if path in pages:
            if parts.fragment and unquote(parts.fragment) not in pages[path].ids:
                raise ValueError(f"Missing fragment: {route} -> {ref}")
        elif not (SITE/path).is_file() or not (SITE/path).resolve().is_relative_to(SITE):
            raise ValueError(f"Missing file: {route} -> {ref}")

    version = json.loads((ROOT/"package.json").read_text())["version"]
    if f"hence-lang-cli-{version}.tgz" not in (SITE/"docs/index.html").read_text():
        raise ValueError("Installation guide does not reference the current CLI package")
    titles = set()
    for route, page in pages.items():
        meta = page.meta
        releases = [(urljoin(page.canonical, href), label.strip()) for href, label in page.releases]
        if releases != [(base + "docs/beta/", version)]:
            raise ValueError(f"Incorrect release link or version at /{route}")
        if page.lang != "en" or meta.get("og:locale") != "en_US":
            raise ValueError(f"Incorrect language at {route}")
        docs_controls = (page.dialog, page.search, "find" in page.ids, "hence-results" in page.ids,
                         any(ref.endswith("assets/site.js") for ref in page.links))
        if any(present != bool(route) for present in docs_controls):
            raise ValueError(f"Search must appear only in documentation at /{route}")
        if page.canonical != base + quote(route) or meta.get("og:url") != page.canonical:
            raise ValueError(f"Inconsistent canonical at {route}")
        if (not page.title or page.title in titles or not meta.get("description")
                or route not in moved and "index" not in meta.get("robots", "").split(",")
                or meta.get("og:title") != page.title or meta.get("og:description") != meta["description"]
                or meta.get("og:image") != base + "assets/social.png"):
            raise ValueError(f"Invalid title or metadata at {route}")
        titles.add(page.title)
        for ref in set(page.links + [meta["og:image"]]):
            link(route, ref)

    # The page for missing addresses is shown at any depth, so it needs full links.
    absent = Page(SITE/"404.html")
    if absent.meta.get("robots") != "noindex,follow" or any(not urlsplit(ref).netloc for ref in absent.links if not ref.startswith("#")):
        raise ValueError("404.html is open to search engines or has a link that depends on its address")
    for ref in set(absent.links):
        link("", ref)

    index = json.loads((SITE/"search.json").read_text())
    if {unquote(ref.split("#")[0]) for ref, *_ in index} != pages.keys() - moved - {""}:
        raise ValueError("Search coverage differs from published documentation")
    for ref, *_ in index:
        link("", ref)
    # What the empty search box proposes has to find something.
    proposed = re.findall("“(.*?)”", re.search(r"message\(\"Try (.*?)\"\)", (SITE/"assets/site.js").read_text())[1])
    for words in proposed:
        if not any(words.lower() in " ".join(fields).lower() for _, *fields in index):
            raise ValueError(f"The search box proposes “{words}”, which finds nothing")
    if not proposed:
        raise ValueError("The search box proposes nothing")
    print(f"Validated metadata, links and fragments of {len(pages)} pages, {len(moved)} of them at old addresses, and {len(index)} search results")


if __name__ == "__main__":
    check()
