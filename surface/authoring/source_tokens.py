"""Compare .vive files at two Git revisions without changing the checkout."""
import argparse
import io
import json
import subprocess

import tiktoken

from source_text import omit_comments, omit_payloads


def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], **kwargs)


def inventory(revision, paths, excluded):
    tree = git("ls-tree", "-rz", "--full-tree", revision, "--", *paths)
    files = {}
    for entry in tree.decode().split("\0"):
        if not entry.endswith(".vive"):
            continue
        metadata, path = entry.split("\t", 1)
        mode, _, blob = metadata.split()
        if mode in ("100644", "100755") and not path.startswith(excluded):
            files[path] = blob
    return files


def read_sources(blobs):
    requests = "".join(blob + "\n" for blob in blobs).encode()
    data = io.BytesIO(git("cat-file", "--batch", input=requests))
    sources = {}
    while header := data.readline():
        blob, _, size = header.decode().split()
        sources[blob] = data.read(int(size)).decode()
        data.read(1)  # Git appends a newline after each object.
    return sources


def compare(before, after, sources, encoding):
    encode = tiktoken.get_encoding(encoding).encode_ordinary
    costs = {blob: len(encode(source)) for blob, source in sources.items()}
    shared = before.keys() & after.keys()
    pairs = [(costs[before[p]], costs[after[p]]) for p in shared]
    return {
        "matched": {
            "files": len(shared),
            "before": sum(a for a, b in pairs),
            "after": sum(b for a, b in pairs),
            "shorter": sum(b < a for a, b in pairs),
            "tied": sum(b == a for a, b in pairs),
            "longer": sum(b > a for a, b in pairs),
        },
        "changed": {
            p: {"before": costs[before[p]], "after": costs[after[p]]}
            for p in sorted(shared) if before[p] != after[p]
        },
        "added": {p: costs[after[p]] for p in sorted(after.keys() - shared)},
        "removed": {p: costs[before[p]] for p in sorted(before.keys() - shared)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", help="baseline commit")
    parser.add_argument("after", help="candidate commit")
    parser.add_argument("paths", nargs="*", help="files or directories relative to the repository root")
    parser.add_argument("--exclude", action="append", default=[], help="directory to omit (repeatable)")
    parser.add_argument("--omit-comments", action="store_true", help="exclude Vive comments")
    parser.add_argument("--omit-tables", nargs="+", default=[], metavar="NAME",
                        help="exclude payloads of the named literal tables")
    args = parser.parse_args()
    revisions = [git("rev-parse", rev + "^{commit}").decode().strip()
                 for rev in (args.before, args.after)]
    excluded = tuple(path.rstrip("/") + "/" for path in args.exclude)
    before, after = [inventory(rev, args.paths, excluded) for rev in revisions]
    sources = read_sources(set(before.values()) | set(after.values()))
    report = {"before": revisions[0], "after": revisions[1],
              "paths": args.paths, "excluded": args.exclude, "tiktoken": tiktoken.__version__}
    if args.omit_comments:
        sources = {blob: omit_comments(text) for blob, text in sources.items()}
        report["omit_comments"] = True
    if args.omit_tables:
        names = set(args.omit_tables)
        omitted = {}
        for blob, text in sources.items():
            sources[blob], omitted[blob] = omit_payloads(text, names)
        report["omitted_tables"] = {"names": args.omit_tables,
                                    "before": sum(omitted[blob] for blob in before.values()),
                                    "after": sum(omitted[blob] for blob in after.values())}
    for encoding in ("cl100k_base", "o200k_base"):
        report[encoding] = compare(before, after, sources, encoding)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
