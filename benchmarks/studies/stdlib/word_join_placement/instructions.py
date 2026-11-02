"""Count one complete join under the original eager-bound Callgrind marker."""
import os
import subprocess

from benchmarks.studies.core.optimizer.instructions import guest_instructions
from model import SHAPES, digest


def profile(args, built):
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    directory = args.out / "callgrind"
    directory.mkdir(exist_ok=True)
    rows = []
    for role, variants in built["products"].items():
        for layout, product in variants.items():
            for case in args.case or SHAPES:
                shape = SHAPES[case][int(args.original)]
                raw = directory / f"{role}-{layout}-{case}.out"
                result = subprocess.run(["valgrind", "--tool=callgrind", "--collect-atstart=no",
                                         "--toggle-collect=join_work", "--cache-sim=no", "--branch-sim=no",
                                         "--callgrind-out-file=" + str(raw), product["executable"],
                                         *map(str, shape), "1"], env=os.environ | {"LD_BIND_NOW": "1"},
                                        check=True, capture_output=True, text=True)
                raw.with_suffix(".log").write_text(result.stderr)
                observed, elapsed = map(int, result.stdout.split())
                if observed != digest(shape) or elapsed <= 0:
                    raise ValueError((role, layout, case, observed, elapsed))
                total = guest_instructions(raw)
                rows.append(dict(role=role, layout=layout, case=case, shape=shape,
                                 digest=observed, guest_Ir=total, raw=str(raw.relative_to(args.out))))
    return {"marker": "join_work", "calls": 1, "LD_BIND_NOW": "1", "rows": rows}
