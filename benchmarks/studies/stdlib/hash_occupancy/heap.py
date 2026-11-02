"""Count the live map and its construction peak at the original fixed capacities."""

import argparse
import gzip
import json
import os
import subprocess
from pathlib import Path

from prepare import ROOT, products_for


HERE = Path(__file__).resolve().parent
FIELDS = ("bytes", "usable_bytes", "blocks", "allocation_requests", "peak_bytes", "peak_usable_bytes")


def observe(program, original):
    reserve, members = original["reserve"], original["members"]
    values = subprocess.check_output(
        [program, str(reserve), str(int(members == 65))], text=True
    ).split()
    actual = dict(zip(FIELDS, map(int, values), strict=True))
    return {
        "arm": original["arm"],
        "reserve": reserve,
        "members": members,
        "observed": actual,
        "original": {field: original[field] for field in FIELDS},
        "changed": [field for field in FIELDS if actual[field] != original[field]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("fixed", "linked"))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_HISTORY_CACHE", ROOT / ".research-cache/hash-occupancy")))
    parser.add_argument("--products", type=Path, help="reuse an explicit program manifest")
    parser.add_argument("--reserve", type=int, choices=(257, 514, 1028, 2056, 4112, 8224), default=257)
    parser.add_argument("--members", type=int, choices=(65, 257), default=65)
    parser.add_argument("--all", action="store_true", help="run all twelve reserve and population combinations")
    parser.add_argument("--history-only", action="store_true", help="read all original allocator rows")
    parser.add_argument("--expect-original", action="store_true", help="require all six requested/glibc fields to match")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    with gzip.open(HERE / "heap-originals.json.gz", "rt") as source:
        original = json.load(source)[args.study]
    if args.history_only:
        report = {"study": args.study, "origin": "historical", "rows": original}
    else:
        products = products_for(args.cache, args.products, "heap-" + args.study)["heap"][args.study]
        selected = [
            row for row in original
            if args.all or (row["reserve"], row["members"]) == (args.reserve, args.members)
        ]
        rows = [observe(products[row["arm"]], row) for row in selected]
        report = {"study": args.study, "origin": "live", "rows": rows}
        if args.expect_original and any(row["changed"] for row in rows):
            raise ValueError(f"allocator fields differ: {[row for row in rows if row['changed']]}")
    result = json.dumps(report, indent=2) + "\n"
    if args.json_out:
        args.json_out.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
