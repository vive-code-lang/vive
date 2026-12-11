"""Find the manual and its historical sources in a checkout or source archive."""

from collections import Counter
from functools import cache
from html.parser import HTMLParser
import os
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]

# These records contain links to files in the revision that produced them.
RECORDS = (
    "benchmarks/studies/core/optimizer/history/",
    "benchmarks/studies/core/page_cursors/HISTORY.md",
    "benchmarks/studies/core/scoped_history/",
    "benchmarks/studies/defradb/service_history/",
    "benchmarks/studies/ffmpeg/reservation_products/",
    "docs/vive/",
    "surface/design/token-syntax/",
    "surface/design/resource-copyable-matches.md",
)
READERS = {
    "benchmarks/studies/ffmpeg/reservation_products/README.md",
    "docs/vive/index.md",
}


def is_guide(path):
    name = path.relative_to(ROOT)
    if name.as_posix() in READERS or name.is_relative_to("surface/tests/results"):
        return True
    return (
        not name.as_posix().startswith(RECORDS)
        and not {"checkpoints", "results"}.intersection(name.parts)
        and not re.search(r"\d{4}-\d{2}-\d{2}", name.as_posix())
        and name.name not in {"HANDOVER.md", "RESULTS.md", "RESULT.md", "QUALIFIED.md", "WORK_LOG.md"}
    )


def archive_files():
    """Enumerate a source download without scanning local tools or generated pages."""
    generated = {"site", "node_modules", "playwright-report", "__pycache__"}
    local_outputs = {ROOT / "experiments/out", ROOT / "assets/brand/generated",
                     ROOT / "ports/defradb", ROOT / "ports/ffmpeg"}
    for directory, folders, files in os.walk(ROOT):
        base = Path(directory)
        folders[:] = [
            name for name in folders
            if (not name.startswith(".") or name == ".github")
            and name not in generated and base / name not in local_outputs
        ]
        for name in files:
            if name not in {"LOCAL_AGENTS.md", "CLAUDE.local.md"}:
                yield base / name


def repository_files():
    """Use the index and visible additions so restored payloads stay out of the manual."""
    if (ROOT / ".git").exists() and shutil.which("git"):
        listed = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
            cwd=ROOT,
        )
        files = (ROOT / os.fsdecode(name) for name in listed.split(b"\0") if name)
    else:
        files = archive_files()
    return {path for path in files if path.is_file()}


def documentation_sources(files=None):
    files = repository_files() if files is None else files
    return sorted(p for p in files if p.suffix == ".md")


def maintained_guides(sources=None):
    """Include component manuals that readers find through search."""
    read_page.cache_clear()
    sources = documentation_sources() if sources is None else sources
    return [path for path in sources if is_guide(path)]


def document_parser():
    """Use the same heading fragments in the guide reader and its link check."""
    import markdown

    assigned = set()

    def slugify(value, separator):
        base = re.sub(r"[^\w -]", "", value.lower()).replace(" ", separator)
        slug = base
        count = 0
        while slug in assigned:
            count += 1
            slug = f"{base}-{count}"
        assigned.add(slug)
        return slug

    return markdown.Markdown(
        extensions=["fenced_code", "tables", "toc", "sane_lists"],
        extension_configs={"toc": {"toc_depth": "2-3", "slugify": slugify}},
    )


class Page(HTMLParser):
    def __init__(self, content, toc=""):
        super().__init__()
        self.content = content
        self.toc = toc
        self.ids = Counter()
        self.links = []
        self.feed(content)
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key == "id":
                self.ids[value] += 1
            elif tag == "a" and key == "name":
                # Named anchors resolve fragments without declaring an ID.
                self.ids.setdefault(value, 0)
            if key in ("href", "src", "poster"):
                self.links.append(value)
            if key == "srcset":
                self.links.extend(
                    candidate.split()[0] for candidate in value.split(",") if candidate.strip()
                )


@cache
def read_page(path):
    text = path.read_text(encoding="utf-8")
    if path.suffix == ".md":
        parser = document_parser()
        return Page(parser.convert(text), parser.toc)
    return Page(text)


def source_target(source, path):
    """Resolve a decoded local URL path, including a directory's README."""
    if not path:
        return source
    base = ROOT if path.startswith("/") else source.parent
    target = (base / path.lstrip("/")).resolve()
    if target.is_dir() and (target / "README.md").is_file():
        target = target / "README.md"
    return target


def local_urls(links):
    for link in links:
        url = urlsplit(link)
        if not url.netloc and not url.scheme:
            yield link, unquote(url.path), unquote(url.fragment)


def local_links(source):
    for link, path, fragment in local_urls(read_page(source).links):
        yield link, source_target(source, path), fragment


def check_html_links(root, pages):
    """Check generated pages against their shared tree and return the link count."""
    root = root.resolve()

    @cache
    def resolve(base, path):
        target = (base / path).resolve()
        if target.is_relative_to(root) and (target in pages or target.exists()):
            return target

    ids = {path: page.ids for path, page in pages.items()}
    count = 0
    for source, page in pages.items():
        folder = source.parent
        for link, path, fragment in local_urls(page.links):
            base = root if path.startswith("/") else folder
            target = resolve(base, path.lstrip("/") if path else source.name)
            assert target is not None, (source, link)
            if fragment and target.suffix == ".html":
                if target not in ids:
                    ids[target] = Page(target.read_text()).ids
                assert fragment in ids[target], (source, link)
            count += 1
    return count
