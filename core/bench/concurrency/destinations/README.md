# Task-group publication

Compare the cost of claiming, computing and collecting the same ordered jobs
with two versions of [tasks.vive](../../../std/tasks.vive). The old queue
published through a retrying sparse insertion while holding the job lock.
The new queue claims a single-use destination while holding the lock, writes
the result after unlock, and counts completed slots after joining.

From the repository root, run

```sh
git show 850b6252e4:core/std/tasks.vive > /tmp/tasks-before.vive
(cd core && lake build nativeC)
python3 core/bench/concurrency/destinations/run.py \
  --before /tmp/tasks-before.vive --out /tmp/task-times.json
```

Both builds use the same package-independent Core frontend, optimizer,
C compiler (`CC` or Clang at `-O3`), sync provider and runtime.
The [fixture](group.vive) prepares 4,096 jobs, starts the group, collects the
results in input order and computes an index-weighted checksum. The
[runner](run.py) checks every invocation against an independent Python
calculation. The default compares one and four workers and either no
computation or 1,024 dependent mixing steps per job.

One warm-up per arm and shape precedes 40 alternating pairs. The clock covers
the complete call through ctypes, including initialization, allocation, thread
startup and join, ordered collection and cleanup. The JSON contains every
duration in nanoseconds, the medians and each checksum. The comparison
isolates the change in queue libraries, including the different lock scope,
atomic claim and final count. It cannot separate their individual costs.
See the [sync checks](../../../std/tests/sync/check.py) for cancellation and
fault-injection tests.
