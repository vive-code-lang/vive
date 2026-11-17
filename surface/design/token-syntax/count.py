"""Recount the design sketches and the physical production corpus with o200k_base."""
from collections import Counter
from pathlib import Path
import argparse
import re
import subprocess

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
BASE = "5829dba0b02769b14998b22ce41e462879da5f14"
SURFACE = "546ccd6589c7a21956c0f346b9c81bb74adabe71"
EARLIER_CORE = "2d03dfdce94e42611aa15a46066918e850d6ec19"
EXCLUDED_DIRECTORIES = {"tests", "test", "fixtures", "results", "authoring", "bench", "upstream"}
PROC = re.compile(r"^(?:(?:private|policy) )?proc (\S+) (?:cold )?in [^\n]+\n(.*?)^end(?=\n|$)", re.M | re.S)
TABLE = re.compile(r"^((?:(?:private|policy) )?table (\S+) [^\n]+\n)(.*?)(^end(?=\n|$))", re.M | re.S)
SKETCH = re.compile(r"^### `([^\n`]+)`\n\n```vive\n(.*?)^```$", re.M | re.S)

# Frozen format data. Deliberately retain protocol text, dispatch tables,
# masks, assembly, map declarations and regular or unrolled program logic.
PAYLOADS = {
    "ports/defradb/natural_json/syntax_print.vive": {"print_boundary"},
    "ports/ffmpeg/amr_bits/narrowband_gains.vive": None,
    "ports/ffmpeg/h264_entropy/tables.vive": None,
    "ports/ffmpeg/mace/decode.vive": {"outer_delta", "middle_delta"},
    "ports/ffmpeg/mjpeg/default_huffman.vive": None,
    "ports/ffmpeg/mpaudio/bands.vive": {"mp3_long_bands", "mp3_short_band"},
    "ports/ffmpeg/mpaudio/huffman_tables.vive": None,
    "ports/ffmpeg/mpaudio/synthesis.vive": {"synth_window"},
    "ports/ffmpeg/vp8/tables.vive": None,
    "ports/ffmpeg/wavpack/math.vive": {"wv_exp2_table", "wv_log2_table"},
}

def read_revision(revision, paths):
    requests = "".join(f"{revision}:{path}\n" for path in paths)
    result = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input=requests.encode(),
                            stdout=subprocess.PIPE, check=True).stdout
    pos = 0
    sources = {}
    for path in paths:
        end = result.index(b"\n", pos)
        size = int(result[pos:end].split()[-1])
        sources[path] = result[end+1:end+1+size].decode()
        pos = end + size + 2
    return sources

def omit_comments(text):
    lines = []
    block = asm = False
    for line in text.splitlines():
        if asm and line.lstrip().startswith("|"):
            lines.append(line)
            continue
        quote = None
        parts = []
        comment = block
        i = 0
        while i < len(line):
            c, pair = line[i], line[i:i+2]
            if block:
                if pair == "*/":
                    block = False
                    i += 2
                else:
                    i += 1
            elif quote:
                parts.append(c)
                i += 1
                if c == "\\" and i < len(line):
                    parts.append(line[i])
                    i += 1
                elif c == quote:
                    quote = None
            elif pair == "/*":
                comment = block = True
                parts.append(" ")
                i += 2
            elif c == "#" or pair == "//":
                comment = True
                break
            else:
                if c in ('"', "`"):
                    quote = c
                parts.append(c)
                i += 1
        code = "".join(parts)
        if comment:
            code = code.rstrip()
            if not code:
                continue
        if re.match(r"^(?:(?:private|policy) )?asm proc ", code.lstrip()):
            asm = True
        elif code.strip() == "end":
            asm = False
        lines.append(code)
    return "\n".join(lines) + ("\n" if lines else "")

def omit_payloads(path, text):
    if path not in PAYLOADS:
        return text, 0
    removed = 0
    def keep_declaration(match):
        nonlocal removed
        names = PAYLOADS[path]
        if names is None or match[2] in names:
            removed += 1
            return match[1] + match[4]
        return match[0]
    return TABLE.sub(keep_declaration, text), removed

def factored_sources(paths, baseline_paths):
    """Charge new implementation modules once across the original roots."""
    seen = set(paths)
    pending = list(paths)
    added = []
    while pending:
        path = pending.pop()
        text = omit_comments((ROOT / path).read_text())
        for target in re.findall(r"^import[ \t]+(\S+\.vive)[ \t]*$", text, re.M):
            child = ((ROOT / path).parent / target).resolve()
            if not child.is_relative_to(ROOT) or not child.is_file():
                continue
            name = child.relative_to(ROOT).as_posix()
            if name in seen:
                continue
            seen.add(name)
            pending.append(name)
            if name not in baseline_paths:
                added.append(name)
    return sorted(added)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--working-tree", action="store_true", help="also count the current production implementations")
    args = parser.parse_args()
    paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", BASE,
                                     "--", "core/std", "ports"], cwd=ROOT, text=True).splitlines()
    paths = [p for p in paths if p.endswith(".vive") and not EXCLUDED_DIRECTORIES.intersection(Path(p).parts)]
    baseline_paths = set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", BASE], cwd=ROOT, text=True).splitlines()) if args.working_tree else set()
    baseline = read_revision(BASE, paths)
    paths = [p for p in paths if not re.search(r"^module ", baseline[p], re.M)]
    physical = read_revision(SURFACE, paths)
    scalar_paths = [p for p in paths if any(m[2].lstrip().startswith("surface ") for m in PROC.finditer(baseline[p]))]
    originals = read_revision(EARLIER_CORE, scalar_paths)
    enc = tiktoken.get_encoding("o200k_base")
    def tokens(s):
        return len(enc.encode_ordinary(s))
    sketches = dict(SKETCH.findall(Path(__file__).with_name("sketches.md").read_text()))
    totals, samples = Counter(), Counter()
    cohorts = {subsystem: Counter() for subsystem in ("stdlib", "defradb", "ffmpeg")}
    def subsystem(path):
        return "stdlib" if path.startswith("core/std/") else path.split("/")[1]
    replaced = tables = 0
    for path in paths:
        core = baseline[path]
        if path in originals:
            old = {m[1]: m for m in PROC.finditer(originals[path])}
            def recover(match):
                nonlocal replaced
                if not match[2].lstrip().startswith("surface "):
                    return match[0]
                original = old[match[1]]
                if original[0].splitlines()[0] != match[0].splitlines()[0] or original[2].lstrip().startswith("surface "):
                    raise ValueError(f"{path}: missing matching Core body for {match[1]}")
                replaced += 1
                return original[0]
            core = PROC.sub(recover, core)
        code = omit_comments(core)
        eligible, removed = omit_payloads(path, code)
        tables += removed
        current, _ = omit_payloads(path, omit_comments(physical[path]))
        row = Counter(core=tokens(eligible), surface=tokens(current))
        if args.working_tree:
            source, _ = omit_payloads(path, omit_comments((ROOT / path).read_text()))
            row["working_tree"] = tokens(source)
            cohorts[subsystem(path)].update(row)
        totals.update(row)
        totals.update(full_core=tokens(code), outside_procedures=tokens(PROC.sub("", eligible)))
        if path in sketches:
            proposed, _ = omit_payloads(path, omit_comments(sketches.pop(path)))
            row["sketch"] = tokens(proposed)
            samples.update(row)
            print(path, *(row[k] for k in ("core", "surface", "sketch", "working_tree") if k in row))
    if args.working_tree:
        helpers = factored_sources(paths, baseline_paths)
        shared = 0
        for path in helpers:
            text, _ = omit_payloads(path, omit_comments((ROOT / path).read_text()))
            size = tokens(text)
            shared += size
            cohorts[subsystem(path)]["working_tree"] += size
        totals["working_tree"] += shared
        print(f"Eligible tokens in {len(helpers)} added shared modules: {shared}")
        for name, counts in cohorts.items():
            print(name, dict(counts))
    if sketches:
        raise ValueError(f"unmatched sketches: {list(sketches)}")
    print(f"{len(paths)} physical files, {replaced} restored bodies, {tables} excluded payloads")
    print("Corpus", dict(totals))
    print("Sketches", dict(samples))

if __name__ == "__main__":
    main()
