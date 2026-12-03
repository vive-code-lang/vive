"""Discover the guides linked from Vive's reader and contributor entry points."""

from functools import cache
from html.parser import HTMLParser
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
ENTRY_POINTS = ("docs/README.md", "README.md", "AGENTS.md")

# Follow citations as far as a historical record. Its internal links
# describe the checkout that produced it.
RECORDS = (
    "benchmarks/studies/core/optimizer/history/",
    "benchmarks/studies/ffmpeg/reservation_products/",
    "docs/vive/",
    "ports/defradb/bench/query_policy/link-results/",
    "ports/defradb/bench/query_policy/stored-link-results/",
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
        self.ids = set()
        self.links = []
        self.feed(content)
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key == "id" or (tag == "a" and key == "name"):
                self.ids.add(value)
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


def local_links(source):
    for link in read_page(source).links:
        url = urlsplit(link)
        if url.netloc or url.scheme:
            continue
        target = source_target(source, unquote(url.path))
        yield link, target, unquote(url.fragment)


def maintained_guides():
    """Return the linked guides in deterministic repository order."""
    read_page.cache_clear()
    pending = [ROOT / path for path in ENTRY_POINTS]
    guides = set()
    while pending:
        source = pending.pop()
        if source in guides:
            continue
        guides.add(source)
        for _, target, _ in local_links(source):
            if (
                target.suffix == ".md"
                and target.is_relative_to(ROOT)
                and is_guide(target)
                and target.is_file()
            ):
                pending.append(target)
    return sorted(guides)
