"""Index numeric tables in the frozen Markdown source versions."""
from collections import Counter
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from source_fields import versions

NUMBER = re.compile(r"(?<![A-Za-z0-9_])[-+]?\d[\d,]*(?:\.\d+)?(?:[eE][-+]?\d+)?(?![A-Za-z0-9_])")
METRIC = re.compile(
    r"\b(?:elapsed|wall(?:[- ](?:time|clock))?|cpu(?:[- ]time)?|latenc(?:y|ies)|throughput|instructions?|"
    r"cycles?|cache misses|branch misses|guest ir|callgrind|rss|footprint|allocations?|mallocs?|reallocs?|"
    r"deallocs?|machine text|program size|binary size|elf|object size|source bytes|source lines|tokens?|"
    r"o200k(?:_base)?|cl100k(?:_base)?|bytes(?:/call)?|ns|µs|μs|ms|seconds?|MiB/s|MB/s|"
    r"ns/(?:call|element|word)|median|p50|p95|p99|speedup|ratio)\b", re.I)
UNIT = re.compile(r"\d[\d,.]*\s*(?:×|%|ns\b|ms\b|µs\b|μs\b|(?:MiB|KiB|kB|MB|GB|bytes)\b|"
                  r"cycles\b|instructions\b|tokens\b)", re.I)
SIGNALS = ("metric column", "metric row or explicit unit", "metric in surrounding text", "unlabelled numeric")


def cells(line):
    return tuple(value.strip() for value in re.split(r"(?<!\\)\|", line.strip().strip("|")))


def tables(text):
    lines = text.splitlines()
    headings = []
    fence = None
    index = 0
    while index + 1 < len(lines):
        line = lines[index]
        marker = re.match(r"^\s*(`{3,}|~{3,})", line)
        if marker:
            if fence is None:
                fence = marker[1][0]
            elif fence == marker[1][0]:
                fence = None
        if fence or marker:
            index += 1
            continue
        heading = re.match(r"^(#{1,6})\s+(.+)", line)
        if heading:
            depth = len(heading[1])
            headings = [(d, h) for d, h in headings if d < depth] + [(depth, heading[2])]
        separator = cells(lines[index + 1])
        if "|" not in line or len(separator) < 2 or not all(re.fullmatch(r":?-{3,}:?", c) for c in separator):
            index += 1
            continue
        header = cells(line)
        rows = []
        end = index + 2
        while end < len(lines) and "|" in lines[end] and not lines[end].strip().startswith(("```", "~~~")):
            values = cells(lines[end])
            if len(values) != len(header):
                break
            rows.append(values)
            end += 1
        if rows:
            counts = [sum(len(NUMBER.findall(row[col])) for row in rows) for col in range(len(header))]
            heading_text = " / ".join(title for _, title in headings)
            nearby = " ".join(value.strip() for value in lines[max(0, index - 4):index]
                              if value.strip() and "|" not in value)[-540:]
            if any(METRIC.search(title) and count for title, count in zip(header, counts)):
                signal = SIGNALS[0]
            elif (any(METRIC.search(row[0]) and any(NUMBER.search(v) for v in row[1:]) for row in rows)
                  or any(UNIT.search(v) for row in rows for v in row[1:])):
                signal = SIGNALS[1]
            elif METRIC.search(heading_text + " " + nearby) and any(counts[1:]):
                signal = SIGNALS[2]
            else:
                signal = SIGNALS[3] if any(counts) else None
            yield index + 1, heading_text, header, tuple(rows), counts, signal
        index = max(end, index + 1)


def collect(git, log, public):
    sources, commits = versions(log, public, (".md",))
    entries = {}
    with_tables = set()
    appearances = 0
    process = subprocess.Popen([*git, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for blob, paths in sources.items():
        process.stdin.write((blob + "\n").encode())
        process.stdin.flush()
        size = int(process.stdout.readline().split()[-1])
        content = process.stdout.read(size).decode(errors="replace")
        process.stdout.read(1)
        for line, heading, header, rows, counts, signal in tables(content):
            appearances += len(paths)
            with_tables.add(blob)
            if signal is None:
                continue
            for path, revision in paths.items():
                key = (path, header, rows)
                prior = entries.get(key)
                score = (SIGNALS.index(signal), revision not in public)
                if prior is None or score < (SIGNALS.index(prior["signal"]), prior["pin"] not in public):
                    entries[key] = {"path": path, "pin": revision, "git_blob": blob, "line": line, "heading": heading,
                                    "header": header, "rows": len(rows), "numbers_by_column": counts,
                                    "signal": signal, "source_versions": prior["source_versions"] if prior else 0}
                entries[key]["source_versions"] += 1
    process.stdin.close()
    process.stdout.close()
    if process.wait():
        raise RuntimeError("Git could not read the frozen Markdown blobs")
    indexed = sorted(entries.values(), key=lambda row: (row["path"], row["heading"], row["line"], row["pin"]))
    signals = Counter(row["signal"] for row in indexed)
    return indexed, {
        "frozen_commits": len(commits), "markdown_blobs": len(sources),
        "markdown_paths": len({path for paths in sources.values() for path in paths}),
        "blobs_with_tables": len(with_tables), "table_appearances_across_source_versions": appearances,
        "paths_with_numeric_tables": len({row["path"] for row in indexed}),
        "distinct_numeric_tables_per_path": len(indexed), "signals": dict(signals),
        "measurement_candidates": len(indexed) - signals[SIGNALS[-1]],
        "scope": "A numeric table or metric label locates source for review. Fixture extents, target budgets, "
                 "qualification outcomes and repeated summaries also appear. Table counts are independent "
                 "of the structured numeric census and of the workdir reservation inventory.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--public-only", action="store_true", help="inspect only the ancestry of the public cutoff")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    cutoff = json.loads((HERE / "heads.json").read_text())
    tips = [cutoff["public_tip"]] if args.public_only else cutoff["tips"]
    git = ["git", "--no-lazy-fetch", "-C", str(ROOT)]
    public = set(subprocess.check_output([*git, "rev-list", cutoff["public_tip"]], text=True).splitlines())
    with tempfile.TemporaryDirectory(prefix="vive-markdown-census-") as temporary:
        log = Path(temporary) / "raw.log"
        with log.open("w") as output:
            subprocess.run([*git, "log", "--stdin", "--root", "--no-renames", "--diff-merges=first-parent",
                            "--no-abbrev", "--raw", "--format=@@%H"], input="\n".join(tips) + "\n",
                           text=True, stdout=output, check=True)
        indexed, summary = collect(git, log, public)
    with (args.out / "markdown-tables.jsonl.gz").open("wb") as output:
        with gzip.GzipFile(filename="", fileobj=output, mode="wb", mtime=0) as compressed:
            for row in indexed:
                compressed.write((json.dumps(row, separators=(",", ":")) + "\n").encode())
    (args.out / "markdown-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
