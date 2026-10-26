"""Count the two-stream application against its direct parent with the frozen FFmpeg counter."""
import argparse
import json
from pathlib import Path
import re
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import tiktoken

PORT = Path(__file__).resolve().parents[4]
ROOT = PORT.parents[1]
AFTER = "b9d23b1eea1487a30895d9713829ff247cdb302d"
HELPER = "58450412c838a3e33d4b22b0227e13429923bbc1"
HELPER_FILES = ("reference.py", "source_cost.py", "results/recode/authoring/count.py")
CHECKED = ("transcode/media.vive", "encode/codec.vive", "recode/parallel.vive")
STAGES = "recode/stages.vive"
GROUPS = {
    "checked": CHECKED,
    "native_adapters": ("encode/host.c", "recode/host.c", "recode/host.h", "recode/parallel.c", "recode/parallel.h"),
    "native_command_wiring": ("encode/command.c",),
    "verification": ("recode/av/check.py", "recode/av/custody.py", "recode/parallel_custody_check.py"),
    "documentation": ("recode/av/README.md",),
}
# New PCM/mux trace declarations, implementations, disabled macro and call sites at AFTER.
TRACE_LINES = {"recode/parallel.c": ((77, 90), (94, 94), (256, 256), (259, 259), (316, 316), (357, 357)),
               "recode/parallel.h": ((31, 34),), "encode/host.c": ((406, 408),)}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def source(ref, path):
    return git("show", f"{ref}:ports/ffmpeg/{path}")


def procedure_inventory(helper, old, new):
    modules = {}
    prior, current = {}, {}
    for path in (*CHECKED, STAGES):
        a, b = helper.procedures(old[path]), helper.procedures(new[path])
        assert not (current.keys() & b.keys()), "ambiguous procedure name in this four-module graph"
        prior.update(a)
        current.update(b)
        modules[path] = {"added": sorted(b.keys()-a.keys()),
                         "modified": sorted(n for n in a.keys() & b.keys() if a[n] != b[n]),
                         "removed": sorted(a.keys()-b.keys()),
                         "unchanged_count": sum(a[n] == b[n] for n in a.keys() & b.keys())}
    seen, todo = set(), ["parallel_decode", "parallel_encode"]
    while todo:
        name = todo.pop()
        if name in seen or name not in current:
            continue
        seen.add(name)
        todo.extend(re.findall(r"^\s*(?:\w+:\s*)?call\s+(\w+)", current[name], re.M))
    return {"modules": modules, "named_calls_from_both_worker_entries": {
        "added": sorted(seen-prior.keys()),
        "modified": sorted(n for n in seen & prior.keys() if current[n] != prior[n]),
        "unchanged": sorted(n for n in seen & prior.keys() if current[n] == prior[n])}}


def measure(helper):
    before = git("rev-parse", AFTER+"^").strip()
    changed = git("diff", "--name-only", before, AFTER).splitlines()
    files = {p for paths in GROUPS.values() for p in paths}
    assert set(changed) == {"ports/ffmpeg/"+p for p in files}, "unclassified changed path"
    existing = set(git("ls-tree", "-r", "--name-only", before, "--", "ports/ffmpeg").splitlines())
    old = {p: source(before, p) if "ports/ffmpeg/"+p in existing else "" for p in files | {STAGES}}
    new = {p: source(AFTER, p) for p in files | {STAGES}}
    groups = {}
    for group, paths in GROUPS.items():
        rows = {p: helper.diff(old[p], new[p]) for p in paths}
        groups[group] = {"totals": helper.total_delta(rows), "files": rows}
    trace_chunks = []
    without_trace = new.copy()
    for p, ranges in TRACE_LINES.items():
        lines = new[p].splitlines(keepends=True)
        for start, end in ranges:
            trace_chunks.append("".join(lines[start-1:end]))
        without_trace[p] = "".join(line for n, line in enumerate(lines, 1)
                                    if not any(start <= n <= end for start, end in ranges))
    all_native = GROUPS["native_adapters"] + GROUPS["native_command_wiring"]
    return {
        "application_git": AFTER, "direct_parent_git": before, "count_helper_git": HELPER, "tiktoken": tiktoken.__version__,
        "changed_paths": changed, "groups": groups, "checked_procedures": procedure_inventory(helper, old, new),
        "native_including_command_net": helper.subtract(helper.tokens(*(new[p] for p in all_native)),
                                                        helper.tokens(*(old[p] for p in all_native))),
        "new_trace_source_included_in_native": {"inclusive_lines_at_application": TRACE_LINES,
                                               "standalone_chunks": helper.tokens(*trace_chunks),
                                               "native_and_command_net_with_these_lines_removed": helper.subtract(
                                                   helper.tokens(*(without_trace[p] for p in all_native)),
                                                   helper.tokens(*(old[p] for p in all_native)))},
        "complete_checked_modules_once": {"files": [*CHECKED, STAGES],
                                          "before": helper.tokens(*(old[p] for p in (*CHECKED, STAGES))),
                                          "after": helper.tokens(*(new[p] for p in (*CHECKED, STAGES)))},
        "added_checked_declarations_outside_procedure_bodies": {
            p: sorted(set(re.findall(r"^(?:resource |private foreign trusted nounwind proc ).*$", new[p], re.M)) -
                      set(re.findall(r"^(?:resource |private foreign trusted nounwind proc ).*$", old[p], re.M)))
            for p in CHECKED},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if tiktoken.__version__ != "0.13.0":
        raise SystemExit("Install tiktoken==0.13.0")
    with TemporaryDirectory() as temp:
        target = Path(temp) / "ports/ffmpeg"
        for path in HELPER_FILES:
            dst = target / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(source(HELPER, path))
        helper = SimpleNamespace(**run_path(str(target / HELPER_FILES[-1])))
        result = json.dumps(measure(helper), indent=2) + "\n"
    if args.out:
        args.out.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
