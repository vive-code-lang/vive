"""Inventory original C units using the dependency files of an actual FFmpeg build."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory_work import LIBS


def dependencies(path):
    # Discard Clang's phony rules after the object's continued dependency list.
    rule = path.read_text().replace("\\\n", " ").splitlines()[0]
    return [w.replace("\\ ", " ") for w in re.findall(r"(?:\\.|[^\s\\])+", rule.partition(":")[2])]


def audit(stock, source, build, providers):
    stock, source, build = (p.resolve() for p in (stock, source, build))
    providers = [p.resolve() for p in providers]

    @cache
    def classify(name):
        path = (build / name).resolve()
        if path.is_relative_to(source):
            rel = path.relative_to(source)
            base = stock / rel
            original = base.is_file() and path.read_bytes() == base.read_bytes()
            return ("upstream" if original else "changed"), str(rel)
        if any(path.is_relative_to(root) for root in providers):
            return "provider", path.name
        return "host", ""

    rows = []
    for library in (*LIBS, "fftools"):
        for obj in sorted((build / library).rglob("*.o")):
            c = obj.relative_to(build).with_suffix(".c")
            if "tests" in c.parts or not (stock / c).is_file():
                continue
            receipt = obj.with_suffix(".d")
            seen = [classify(dep) for dep in dependencies(receipt)] if receipt.is_file() else []
            if not any(label == str(c) for kind, label in seen if kind in ("upstream", "changed")):
                rows.append({"unit": str(c), "inputs": "unknown"})
                continue
            changes = {label for kind, label in seen if kind in ("changed", "provider")}
            state = "includes a substitution" if changes else "upstream source inputs"
            rows.append({"unit": str(c), "inputs": state, "lines": len((stock / c).read_bytes().splitlines()),
                         **({"changes": sorted(changes)} if changes else {})})
    return {"counts": dict(Counter(row["inputs"] for row in rows)), "objects": rows}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path, help="pinned pristine FFmpeg source")
    p.add_argument("--source", required=True, type=Path, help="the sources actually compiled")
    p.add_argument("--build", required=True, type=Path, help="configured product with .o and .d files")
    p.add_argument("--provider-root", action="append", default=[], type=Path, help="provider source or installed include tree")
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    report = audit(args.stock, args.source, args.build, args.provider_root)
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["counts"]))


if __name__ == "__main__":
    main()
