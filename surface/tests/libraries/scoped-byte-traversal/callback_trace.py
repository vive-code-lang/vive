"""Observe the frozen scoped-byte callbacks in a Linux debug build."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import consumer

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "core"


def check_equal(label, observed, expected):
    if observed != expected:
        raise ValueError(f"{label}: observed {observed!r}, expected {expected!r}")


def visitor_symbol(source, mapping, core, c):
    # Anchor the probe to the Source visit call and require its ordinary Core
    # window-call counterpart. The generated C for this program has one
    # private call with an inline mutable window as its first argument.
    site, = [i for i, line in enumerate(source.splitlines(), 1) if ":= visit(" in line]
    lines = core.splitlines()
    mapped = [lines[row["core_line"] - 1] for row in mapping["mappings"] if row["line"] == site]
    call, = [line for line in mapped if re.search(r"^\s*call \w+ \w+\[[^\]]+\]", line)]
    proc = call.split()[1]
    if not re.search(r"^private proc " + re.escape(proc) + r" in \w+:mutbytes ", core, re.M):
        raise ValueError(f"no checked private mutable visitor for {call.strip()}")
    symbol, = re.findall(r"\b(\w+)\(\(vv_mutbytes\)\s*\{", c)
    return symbol


def expected_visits(case):
    forecast = case["callback_trace_forecast"]
    backing = case["bytes_before"].copy()
    events = []
    for logical, outcome in zip(forecast["logical_indices"], forecast["ordinary_outcomes"], strict=True):
        before = backing[logical]
        after = before if outcome == "Err7-before-write" else before + logical + 1
        backing[logical] = after
        words = {"Ok": [0, after], "Err19-after-write": [1, 19], "Err7-before-write": [1, 7]}[outcome]
        events.append(dict(logical=logical, offset=logical, length=1, byte_before=before,
                           returned=True, words=words, byte_after=after))
    check_equal(case["id"] + " forecast count", len(events), forecast["callback_entries"])
    return dict(size=len(backing), visits=events)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--gdb", default="gdb")
    parser.add_argument("--report", type=Path, help="save the observed entries and returns")
    args = parser.parse_args()
    packet = json.loads((HERE / "CASES.json").read_text())
    cases = packet["cases"]
    source = HERE / packet["source"]
    results = {}
    with tempfile.TemporaryDirectory(prefix="vive-visit-") as temp:
        work = Path(temp)
        (work / "host.c").write_text(consumer(cases, "vive_traversal", None, packet["native_backing_canaries"]))
        (work / "pointer-contract.h").write_text(
            "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"
            "bool vive_traversal(uint8_t *, size_t, " + "uint64_t, " * 6 + "uint64_t *, uint64_t *);\n")
        for mode in ("inline", "shared"):
            directory = work / mode
            directory.mkdir()
            core, mapping, unit = [directory / name for name in ("emit.vive", "map.json", "emit.c")]
            subprocess.run([ROOT / "surface/vive", "emit-core-export", source, "--entry", packet["entry"],
                            "--export-name", "traversal_run", "--calls", mode, "--core-query", "compiled",
                            "--core-library", ROOT / packet["provider"], "--lake", args.lake,
                            "--output", core, "--map", mapping], check=True)
            c = subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export",
                                         core, "traversal_run", "vive_traversal"], text=True)
            unit.write_text(c)
            visit = visitor_symbol(source.read_text(), json.loads(mapping.read_text()), core.read_text(), c)
            exe = directory / "host"
            subprocess.run([args.cc, "-std=c11", "-O0", "-g", "-I", CORE / "runtime",
                            unit, work / "host.c", "-o", exe], check=True)
            tape = directory / "trace.json"
            subprocess.run([args.gdb, "--nx", "--batch", "--return-child-result", exe,
                            "-ex", "source " + str(HERE / "callback_gdb.py")], check=True,
                           env=dict(os.environ, VIVE_TRACE_VISITOR=visit, VIVE_TRACE_REPORT=str(tape)))
            actual = json.loads(tape.read_text())
            results[mode] = {}
            for case, row in zip(cases, actual, strict=True):
                check_equal(mode + "/" + case["id"], row, expected_visits(case))
                results[mode][case["id"]] = row
            print(f"{mode}: {len(cases)} cases, {sum(len(x['visits']) for x in actual)} observed callbacks")
    if args.report:
        args.report.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
