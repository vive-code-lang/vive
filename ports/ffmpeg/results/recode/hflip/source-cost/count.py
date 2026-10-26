"""Count the authored changes in the compressed MPEG-4 hflip commit and its parent."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

PORT = Path(__file__).resolve().parents[4]
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT))
from results.recode.authoring.count import diff, tokens, total_delta

BEFORE = "58450412c838a3e33d4b22b0227e13429923bbc1"
AFTER = "9e5bd7eff6890479ecba83b62c3e1c100e28e1a7"
VERSION = "0.13.0"
PRODUCTION = ("encode/command.c", "recode/host.c", "recode/host.h", "recode/parallel.c", "recode/parallel.h")
TESTS = ("recode/hflip_check.py", "recode/hflip_frame_check.c", "recode/parallel_check.py", "recode/parallel_trace.py")
DOCS = ("PORTING.md", "recode/README.md")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def measure():
    if tiktoken.__version__ != VERSION:
        raise SystemExit("Install tiktoken==" + VERSION)
    assert git("rev-parse", AFTER + "^").strip() == BEFORE
    changed = git("diff", "--name-only", BEFORE, AFTER).splitlines()
    groups = {}
    originals = set(git("ls-tree", "-r", "--name-only", BEFORE, "--", "ports/ffmpeg").splitlines())
    for name, paths in (("production_c", PRODUCTION), ("tests_and_test_traces", TESTS), ("documentation", DOCS)):
        files = {}
        for short in paths:
            path = "ports/ffmpeg/" + short
            old = git("show", BEFORE + ":" + path) if path in originals else ""
            files[path] = diff(old, git("show", AFTER + ":" + path))
        groups[name] = {"totals": total_delta(files), "files": files}
    measured = {p for group in groups.values() for p in group["files"]}
    assert measured == set(changed), "changed files outside the three reported groups"
    host = git("show", AFTER + ":ports/ffmpeg/recode/host.c")
    trace, = [line for line in host.splitlines(keepends=True) if 'trace_frame("hflip"' in line]
    row = "ports/ffmpeg/hflip.vive"
    return {
        "before_git": BEFORE, "after_git": AFTER, "tiktoken": VERSION,
        "changed_repo_paths": changed,
        "changed_vive_sources": [p for p in changed if p.endswith(".vive")],
        "changed_outside_ports_ffmpeg": [p for p in changed if not p.startswith("ports/ffmpeg/")],
        "groups": groups,
        "diagnostic_call_included_in_production": {"path": "ports/ffmpeg/recode/host.c",
                                                    "source_line": trace.rstrip("\n"), **tokens(trace)},
        "unchanged_row_module": {"path": row, "whole_file_at_after": tokens(git("show", AFTER + ":" + row)),
                                 "included_in_incremental_cost": False},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    output = parser.parse_args().out
    result = json.dumps(measure(), indent=2) + "\n"
    if output:
        output.write_text(result)
    else:
        print(result, end="")
