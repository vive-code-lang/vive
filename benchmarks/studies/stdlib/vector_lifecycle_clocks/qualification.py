"""Regrade the saved timers and run the original independent ownership checkers."""
from collections import defaultdict
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from pathlib import Path
from statistics import median, quantiles
import os
import subprocess
import sys
import tempfile

from prepare import archive, issuer, issuer_lock, source


def regrade(panel):
    rows = panel["children"]
    cases = panel["protocol"]["cases"]
    names = panel["role_order"]
    times = defaultdict(list)
    for i, _, _, _, calls, _, value, *_ in rows:
        if value != panel["digests"][i] * calls & ((1 << 64) - 1):
            raise ValueError(("original returned digest", cases[i], calls))
    for i, block, accepted, members in panel["groups"]:
        subjects = [rows[n] for n in members]
        if any(row[0] != i or row[2] != "full" or row[3] != block for row in subjects):
            raise ValueError(("original child membership", cases[i], block))
        if accepted != all(row[9] >= 0.98 and row[10] == 0 for row in subjects):
            raise ValueError(("original admission", cases[i], block))
        if accepted:
            times[tuple(cases[i])].append({names[r[1]]: r[7] / r[4] for r in subjects})
    for row in panel["ratios"]:
        case = row["kind"], int(row["n"]), int(row["mode"]), row["layout"]
        a, b = row.get("arm", "vive"), row.get("relative_to", "rust")
        blocks = times[case]
        left, right = [v[a] for v in blocks], [v[b] for v in blocks]
        quartiles = quantiles([x / y for x, y in zip(left, right)], n=4, method="inclusive")
        actual = [len(blocks), round(median(left)), round(median(right)), *[f"{v:.5f}" for v in quartiles]]
        expected = [int(row.get("blocks", row.get("pairs"))), int(row.get("arm_ns", row.get("vive_ns"))),
                    int(row.get("other_ns", row.get("rust_ns"))), *[row[k] for k in ("q25", "median", "q75")]]
        if actual != expected:
            raise ValueError((case, a, b, actual, expected))
    return {"case_layouts": len(cases), "physical_children": len(rows),
            "calibrations": sum(r[2] == "pilot" for r in rows), "offered_groups": len(panel["groups"]),
            "admitted_groups": sum(len(v) for v in times.values()), "matched_table_rows": len(panel["ratios"])}


def ownership(args, doc, panel, supplied):
    result = {}
    for edition in dict.fromkeys(panel["roles"].values()):
        entry = doc["editions"][edition]
        pin, subject = entry["public"], entry["subject"]
        core = source(args.repo, args.cache, entry)
        sdk = issuer(args.repo, args.cache, entry["issuer_source"], supplied)
        binary = sdk / ".lake/build/bin"
        if not (binary / "vive").exists():
            with issuer_lock(sdk.parent):
                if not (binary / "vive").exists():
                    subprocess.run([os.environ.get("LAKE", "lake"), "build", "vive"], cwd=sdk, check=True, stdout=sys.stderr)
        host = {"vector-truncate": "positioned-compaction/audit.c", "vector-drain": "vector-shifts/audit.c"}.get(subject)
        inputs = ["owned-vector/owner_trace.h"] + ([host] if host else [])
        missing = ["core/bench/" + name for name in inputs if not (core / "bench" / name).is_file()]
        if missing:
            with issuer_lock(core.parent / "ownership-inputs"):
                archive(args.repo, pin, missing, core.parent)
        spec = spec_from_file_location("owner_history", core / "bench" / subject / "check.py")
        checker = module_from_spec(spec)
        spec.loader.exec_module(checker)
        checker.BIN = binary
        run = checker.run if subject == "vector-truncate" else checker.check
        output = StringIO()
        with tempfile.TemporaryDirectory(dir=args.cache) as temporary, redirect_stdout(output):
            run(Path(temporary), False)
        result[edition] = {"source": pin, "original_checker": "core/bench/" + subject + "/check.py",
                           "output": output.getvalue().strip()}
    return result
