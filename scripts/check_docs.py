"""Check the files and sections readers can open from the maintained guides."""

import sys

from documentation import ROOT, local_links, maintained_guides, read_page


def main():
    guides = maintained_guides()
    checked = failed = 0
    for source in guides:
        for link, target, fragment in local_links(source):
            checked += 1
            if not target.is_relative_to(ROOT) or not target.exists():
                reason = "missing target"
            elif fragment and target.suffix in (".md", ".html") and fragment not in read_page(target).ids:
                reason = "missing section"
            else:
                continue
            print(f"{source.relative_to(ROOT)}: {reason} {link}", file=sys.stderr)
            failed += 1
    print(f"{len(guides)} guides, {checked} local links, {failed} broken")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
