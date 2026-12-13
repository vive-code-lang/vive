# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Print the checked public contracts supplied by each standard module as JSON Lines."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

CORE = Path(__file__).resolve().parents[1] / "core"
sys.path.insert(0, str(CORE))
from tools.packages.compiler import package_compiler, write
from tools.packages.manifest import STDLIB, resolve


def modules():
    root = STDLIB.parent
    return sorted(str(p.relative_to(root).with_suffix(""))
                  for directory in (root, root / "native") for p in directory.glob("*.vive"))


def contracts(selected):
    with tempfile.TemporaryDirectory() as tmp, package_compiler(CORE / ".lake/build/bin/packageCore") as compile:
        work = Path(tmp)
        manifest = work / "vive.toml"
        for name in selected:
            manifest.write_text('[package]\nlanguage = "1"\nname = "client"\nversion = "1"\nsources = []\n'
                                f'[dependencies]\nstd = {{modules = [{json.dumps(name)}]}}\n')
            std, _ = resolve(manifest, [])
            request = write(work / "request", dict(std.source_request(), imports=[]))
            try:
                compile("source-contract", request, work / "result")
            except ValueError as error:
                raise ValueError(f"{name}: {error}") from error
            yield name, json.loads((work / "result").read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="std module selectors (default: all)")
    args = parser.parse_args()
    for name, facts in contracts(sorted(args.modules) or modules()):
        print(json.dumps([name, "module"]))
        for row in facts.pop("vocabulary"):
            print(json.dumps([name, "vocabulary", row["header"], row["type"], row["rows"]]))
        for kind, members in sorted(facts.items()):
            for symbol, contract in sorted(members.items()):
                print(json.dumps([name, kind, symbol, contract], sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
