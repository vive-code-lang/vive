"""Check the files and sections readers can open from the maintained guides."""

import argparse
from functools import cache
from pathlib import Path
import sys

from documentation import ROOT, PageLinks, documentation_sources, maintained_guides, repository_files, source_target


def counted(n, noun):
    return f"{n} {noun}{'s' if n != 1 else ''}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guides", type=Path, nargs="*", help="Markdown files whose outgoing links to check")
    args = parser.parse_args()
    files = repository_files()
    guides = [path.resolve() for path in args.guides] or maintained_guides(documentation_sources(files))
    targets = files | {ROOT}
    for path in files:
        parent = path.parent
        while parent not in targets:
            targets.add(parent)
            parent = parent.parent
    page = cache(PageLinks.read)
    checked = failed = 0
    for source in guides:
        for link, path, fragment in page(source).local_urls():
            target = source_target(source, path)
            checked += 1
            if target not in targets:
                reason = "missing target"
            elif fragment and target.suffix in (".md", ".html") and fragment not in page(target).ids:
                reason = "missing section"
            else:
                continue
            print(f"{source.relative_to(ROOT)}: {reason} {link}", file=sys.stderr)
            failed += 1
    print(f"{counted(len(guides), 'guide')}, {counted(checked, 'local link')}, {failed} broken")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
