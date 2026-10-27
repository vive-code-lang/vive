"""Measure complete MSZH decodes, selected backpointer calls and checked source exports."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "media", "clock", "parent-core", "core", "out"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--first-cli", type=Path)
    cli.add_argument("--first-clock", type=Path)
    cli.add_argument("--swap-clock", type=Path)
    args = cli.parse_args()
    parent = args.parent_core / ".lake/build/bin/nativeC"
    compiler = args.core / ".lake/build/bin/nativeC"
    cases = []
    for frames, loops in ((32, 0), (256, 7)):
        tail = ["-nostdin", "-v", "error", "-stream_loop", loops, "-threads", 1,
                "-i", args.media, "-an", "-f", "null", "-"]
        arms = [("stock", [args.stock, *tail]), ("vive", [args.vive, *tail])]
        if args.first_cli:
            arms.append(("first", [args.first_cli, *tail]))
        cases.append((f"decode-{frames}", arms, 1))
    for back, count in ((1, 128), (2, 128), (3, 128), (4, 128), (17, 128), (17, 4096), (64, 4096)):
        runs = 65536 if count == 128 else 8192
        arms = [(arm, [args.clock, arm, back, count, runs]) for arm in ("stock", "vive", "direct")]
        if args.first_clock:
            arms.append(("first", [args.first_clock, "vive", back, count, runs]))
        cases.append((f"leaf-{back}-{count}", arms, runs))
    if args.swap_clock:
        for width in (8, 64, 2048):
            runs = 65536 if width < 2048 else 8192
            cases.append((f"swap-{width}", [(arm, [args.swap_clock, arm, width, runs])
                          for arm in ("vive", "rust", "cpp")], runs))
    for entry in ("av_backptr", "swap_adjacent"):
        tail = ["export", HERE / "controls.vive", entry, "vive_probe"]
        cases.append(("compile-" + entry, [("parent", [parent, *tail]), ("vive", [compiler, *tail])], 1))
    # Each standalone process includes its normal startup except the leaf clock,
    # which returns the duration of its resident loop. Keep every warmup separately.
    with args.out.open("w") as out:
        for block in range(-2, 24):
            for k in range(len(cases)):
                index = (k + block) % len(cases)
                case, arms, runs = cases[index]
                orders = list(itertools.permutations(arms))
                checks = []
                for position, (arm, cmd) in enumerate(orders[(block+index) % len(orders)]):
                    cmd = list(map(str, cmd))
                    start = time.monotonic_ns()
                    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    wall = time.monotonic_ns() - start
                    if p.returncode:
                        raise RuntimeError((cmd, p.stderr.decode()))
                    ns = wall
                    if case.startswith(("leaf", "swap")):
                        ns, total = map(int, p.stdout.split())
                        checks.append(total)
                    elif case.startswith("compile"):
                        checks.append(p.stdout)
                    record = dict(block=block, case=case, arm=arm, position=position, argv=cmd,
                                  wall_ns=wall, ns=ns, calls=runs, affinity=sorted(os.sched_getaffinity(0)))
                    if case.startswith(("leaf", "swap")):
                        record["sum"] = total
                    out.write(json.dumps(record) + "\n")
                if checks and len(set(checks)) != 1:
                    raise AssertionError(f"different output for {case} in block {block}")
            out.flush()


if __name__ == "__main__":
    main()
