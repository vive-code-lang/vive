"""Build one original collection client and run its reference and native checks."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys


def load_measure(source, family):
    directory = source / "core/bench" / family
    sys.path.insert(0, str(directory))
    spec = importlib.util.spec_from_file_location("lifecycle_measure", directory / "measure.py")
    measure = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(measure)
    return measure


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("family")
    parser.add_argument("kind")
    parser.add_argument("output", type=Path)
    parser.add_argument("--cpp", type=Path)
    parser.add_argument("--unified", action="store_true")
    args = parser.parse_args()
    source = args.source.resolve()
    measure = load_measure(source, args.family)
    measure.KINDS = {args.kind: measure.KINDS[args.kind]}
    out = args.output.resolve()
    original_build = measure.build

    def build(files, here, kinds):
        if args.unified:
            unit = here / "workload.vive"
            unit.write_text(unit.read_text().replace("import storage\n", ""))
        options = {"cpp": args.cpp.resolve()} if args.cpp else {}
        return original_build(files, here, kinds, **options)

    measure.build = build
    measure.controls(out)
    if args.cpp:
        qualify_cpp(args, measure, out)


def qualify_cpp(args, measure, out):
    kind = args.kind
    model = measure.model if args.family in ("hash-storage", "hash-resize") else measure.expected
    witnesses = []
    for layout in measure.LAYOUTS:
        name = f"{kind}-cpp-{layout}"
        shutil.copy2(out / kind / name, out / name)
    for n in (0, 1, 4, 17, *measure.SIZES):
        for mode in measure.MODES:
            operands = (kind, n, mode) if args.family in ("hash-resize", "hash-drain") else (n, mode)
            expected = model(*operands)[0]
            for build in (*measure.LAYOUTS, "audit"):
                exe = out / kind / f"{kind}-cpp-{build}"
                child = subprocess.run([exe, str(n), str(mode), "1"], capture_output=True, text=True, check=True)
                value, _ = map(int, child.stdout.split())
                if value != expected:
                    raise ValueError(f"{exe.name}({n}, {mode}) returned {value}, expected {expected}")
                witnesses.append({"n": n, "mode": mode, "build": build, "value": value,
                                  "allocation_observer": [int(v) for v in child.stderr.split()]})
    (out / "cpp-checks.json").write_text(json.dumps(witnesses) + "\n")


if __name__ == "__main__":
    main()
