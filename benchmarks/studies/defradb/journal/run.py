#!/usr/bin/env python3
"""Run the original whole-store and guarded UTF-8 clients on their retained inputs."""
import argparse
import gzip
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
TITLE_SHAPES = {"real-titles": (19, 1262869), "mixed": (1, 65535), "four-byte": (1, 65536)}
JOURNALS = {"linear": ("clang-18", "gcc-13"), "predicate": ("clang-18", "gcc-13"),
            "word-circuit": ("clang-18",)}


def run(exe, *arguments):
    command = [exe, *map(str, arguments)]
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env={**os.environ, "LD_LIBRARY_PATH": str(exe.parent)}) as child:
        stdout, stderr = child.communicate()
        return child.pid, subprocess.CompletedProcess(command, child.returncode, stdout, stderr)


def check_store(exe, valid, damaged, expected):
    keys = (FIXTURES / "blocks.cids", FIXTURES / "documents.ids")
    _, good = run(exe, valid, *keys)
    _, bad = run(exe, damaged, *keys)
    if good.returncode or good.stdout != expected or good.stderr:
        raise ValueError(f"{exe} returned a different stored block or document head")
    if bad.returncode != 3 or bad.stdout or b"invalid complete sparse document record" not in bad.stderr:
        raise ValueError(f"{exe} did not refuse the damaged journal at row 618")
    return {"valid_output_bytes": len(good.stdout), "damaged_status": bad.returncode,
            "damaged_stderr": bad.stderr.decode().strip()}


def observe(cells, samples, iterations, warmups):
    rows = []
    for name, path, data, shape, products in cells:
        for block in range(samples):
            order = ("reference", "held", "new", "null")
            offset = block % len(order)
            for position, arm in enumerate(order[offset:] + order[:offset]):
                exe = products[arm]
                pid, result = run(exe, path, iterations, warmups)
                if result.returncode:
                    raise RuntimeError(f"{exe} exited {result.returncode}: {result.stderr.decode()}")
                record = json.loads(result.stdout)
                if (record["rows"], record["bytes"], record["iterations"], record["result"]) != (
                        *shape, iterations, str(iterations)):
                    raise ValueError(f"{exe} returned a different scan denominator: {record}")
                rows.append({"cell": name, "block": block, "position": position, "arm": arm, "pid": pid,
                             "physical_product": str(exe), "input": data, **record})
    return rows


def journal(products, work):
    original = gzip.decompress((FIXTURES / "documents.store.gz").read_bytes())
    valid = work / "documents.store"
    valid.write_bytes(original)
    damaged = work / "damaged.store"
    changed = bytearray(original)
    changed[26 + 618 * 1476 + 22] ^= 1
    damaged.write_bytes(changed)
    expected = gzip.decompress((FIXTURES / "expected.bin.gz").read_bytes())
    cells, checks = [], {}
    for epoch, compilers in JOURNALS.items():
        for compiler in compilers:
            name = f"{epoch}/{compiler}"
            home = products / "store" / epoch / compiler
            exes = {}
            for arm in ("reference", "held", "new"):
                product = home / arm
                checks[f"{name}/{arm}"] = check_store(product / "inspect", valid, damaged, expected)
                exes[arm] = product / "reopen"
            exes["null"] = exes["held"]
            cells.append((name, valid, "documents.store", (1197, 1476), exes))
    return cells, checks


def titles(products, work):
    cells = []
    for corpus, shape in TITLE_SHAPES.items():
        path = work / f"{corpus}.frames"
        path.write_bytes(gzip.decompress((FIXTURES / (path.name + ".gz")).read_bytes()))
        for compiler in ("clang-18", "gcc-13"):
            home = products / "titles" / compiler
            exes = {"reference": products / "titles/rust/validate", "held": home / "held/validate",
                    "new": home / "new/validate", "null": home / "held/validate"}
            cells.append((f"{compiler}/{corpus}", path, path.name, shape, exes))
    return cells, {"oracle": "Every original mapped input, length and validity flag is checked before timing."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("reopen", "titles"))
    parser.add_argument("--products", type=Path)
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--samples", type=int, default=4)
    parser.add_argument("--iterations", type=int)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.history:
        result = json.loads((HERE / "history.json").read_text())[args.study]
    else:
        if not args.products:
            parser.error("use --products DIR produced by journal/build.py, or --history for the original records")
        iterations = args.iterations or (1 if args.study == "reopen" else 8)
        with tempfile.TemporaryDirectory() as tmp:
            fn = journal if args.study == "reopen" else titles
            cells, checks = fn(args.products.resolve(), Path(tmp))
            rows = observe(cells, args.samples, iterations, args.warmups)
        result = {"study": args.study, "platform": platform.platform(), "affinity": sorted(os.sched_getaffinity(0)),
                  "samples_per_cell": args.samples,
                  "iterations_per_process": iterations, "qualification": checks, "observations": rows}
    content = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(content)
    else:
        print(content, end="")


if __name__ == "__main__":
    main()
