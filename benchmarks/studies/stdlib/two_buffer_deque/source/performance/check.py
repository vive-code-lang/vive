"""Untimed independent behavior/allocation checks before calibration is allowed."""
import argparse
import csv
import json
import os
from pathlib import Path
import sys

from journal import run, utc
from oracle import KINDS, SMALL, SIZES, expected
from prepare import ARMS


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="prepare.py product directory")
    args = parser.parse_args(argv)
    out = args.out.resolve()
    env = json.loads((out / "environment.json").read_text())
    receipt = out / "checks.json"
    if receipt.exists():
        raise FileExistsError(receipt)
    journal = out / "commands.jsonl"
    counts = dict(reference=0, native=0, sanitized=0, allocation_audits=0)
    started = utc()
    sanitize_env = dict(os.environ, ASAN_OPTIONS="detect_leaks=1:halt_on_error=1", UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    with (out / "allocations.tsv").open("x") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(("kind", "n", "mode", "arm", "allocations", "frees", "resizes", "requested_bytes",
                         "peak_live_bytes", "initial_caps", "peak_caps", "close_caps", "live_at_close", "zero_alloc_pop_attempts"))
        for kind in KINDS:
            for n in (*SMALL, *SIZES):
                for mode in range(6):
                    oracle = expected(kind, n, mode)
                    for arm in ARMS:
                        if arm in ("two", "ring") and n <= 17:
                            source = out / "source/arms" / arm / f"{kind}.vive"
                            p = run(journal, [env["native_c"], "reference", source, "deque_run", n, mode,
                                              "--fuel", "10000000"], cwd=env["core"])
                            actual = json.loads(p.stdout)
                            assert actual == dict(status="ok", result=oracle["digest"]), (kind, n, mode, arm, actual)
                            counts["reference"] += 1
                        for suffix in ("", "-san"):
                            if suffix and arm == "rust":
                                continue
                            p = run(journal, [out / f"{kind}-{arm}{suffix}", n, mode, 1],
                                    env=sanitize_env if suffix else None)
                            actual, elapsed = map(int, p.stdout.split())
                            assert actual == oracle["digest"] and elapsed > 0, (kind, n, mode, arm, suffix, p.stdout)
                            counts["sanitized" if suffix else "native"] += 1
                        p = run(journal, [out / f"{kind}-{arm}-audit", n, mode])
                        actual = json.loads(p.stdout)
                        assert actual["digest"] == oracle["digest"], (kind, n, mode, arm, actual)
                        assert actual["drops"] == oracle["drops"], (kind, n, mode, arm, "release-order")
                        assert actual["live_at_close"] == oracle["live_at_close"], (kind, n, mode, arm, "close-size")
                        assert actual["allocations"] == actual["frees"], (kind, n, mode, arm, "allocation-balance")
                        expected_attempts = n // 4 if mode == 3 else n + 1
                        assert actual["zero_alloc_pop_attempts"] == expected_attempts, (kind, n, mode, arm, "pop-phases")
                        metrics = dict(actual)
                        if arm == "cpp":
                            for key in ("initial_caps", "peak_caps", "close_caps"):
                                metrics[key] = "unavailable"
                        writer.writerow((kind, n, mode, arm, *[metrics[k] for k in
                                          ("allocations", "frees", "resizes", "requested_bytes", "peak_live_bytes",
                                           "initial_caps", "peak_caps", "close_caps", "live_at_close", "zero_alloc_pop_attempts")]))
                        f.flush()
                        counts["allocation_audits"] += 1
    receipt.write_text(json.dumps(dict(status="passed", start_utc=started, end_utc=utc(), counts=counts,
                                       pid=os.getpid(), argv=sys.argv, cwd=str(Path.cwd()),
                                       products=str(out), compiler=env["native_c"], core=env["core"],
                                       source_revision=env["source_revision"],
                                       scope="deque lifecycle microbenchmark; not an actual DefraDB path",
                                       sanitizer_scope=env["sanitizer_scope"],
                                       cpp_capacity="unavailable; UINT64_MAX sentinel in capacity columns"), indent=2) + "\n")
    print(json.dumps(counts))


if __name__ == "__main__":
    main()
