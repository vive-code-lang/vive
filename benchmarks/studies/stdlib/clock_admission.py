"""Run complete clock groups with the original quiet-sibling admission policy."""
from collections import deque
import json
import time

from benchmarks.studies.stdlib.child_clock import busy


def admitted_groups(args, jobs, measure, raw=None):
    pending = deque(jobs)
    observations = []
    while pending:
        job = pending.popleft()
        if args.sibling is not None:
            previous = busy(args.sibling)
            while True:
                time.sleep(0.075)
                current = busy(args.sibling)
                if previous == current:
                    break
                previous = current
        row = measure(job)
        row["accepted"] = all(child["cpu_wall"] >= args.min_cpu_wall and not child["sibling_ticks"]
                              for child in row["children"])
        if raw:
            print(json.dumps(row, separators=(",", ":")), file=raw, flush=True)
        observations.append(row)
        if not row["accepted"]:
            pending.append(job)
    return observations
