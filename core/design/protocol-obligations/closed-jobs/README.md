# Checking progress in a closed worker group

A worker can send its resource to mailbox 5 and wait forever on mailbox 6. Its local ownership check succeeds because the resource is accounted for in mailbox 5. If a library controls all the workers, it can also ask whether their sends and receives will meet. This study implements that second check in a standalone Lean program for a group sharing one resource. [Local job checker](../../../Vive/Transfer.lean) · [Scheduler](../../../Vive/Concurrent.lean) · [Core progress contract](../../../spec/SPEC.md#vc-010)

The checker explores every enabled local task using the actual scheduler step. It accepts only if every reachable branch finishes within the number of instructions plus one exit per worker. Completion means all jobs have exited and the resource has reached cleanup or its receipt. Lean proves that arbitrary finite schedules, including polling blocked jobs, preserve an available next step until completion. It also proves that any sequence that spends the budget running ready tasks has finished. The same decision applies to every concrete resource ID, so the frontend can check once on a formal template. [Definitions and proofs](ClosedJobs.lean)

The three-worker relay shows why the order matters. One worker sends to mailbox 5, waits on 6, and sends again. A second worker relays 5 to 6. If a third worker also listens on 5, it can release the first delivery before the relay gets it. There are 28 completing schedules and one stranded schedule. Giving the third worker mailbox 7 admits all 28 schedules of the revised group.

The scope is a single formal resource, straight-line jobs, selective mailboxes and internal task turns. Cleanup can still await an external event. Arbitrarily often polling the wrong task can postpone completion indefinitely. A library could request the check before launch. The prototype runs as a standalone executable. [Open scheduler and native FIFO experiment](../dynamic-admission/README.md)

## Checking only resource operations

A worker with an empty program and inventory can exit at any time. Its exit changes which tasks the scheduler considers live. It cannot change another task’s next instruction or the location of a resource. The reduced checker explores each enabled send, receive and release. Lean proves that it accepts exactly the same groups as the full scheduler search, for every concrete resource ID. The original budget still counts every physical exit. [Decision equivalence](Reduced.lean)

The scheduler represents its inventory as a function. Repeated moves can leave a long chain of functions to call when inspecting a mailbox. The cached checker saves the current contents of places used by the group before exploring its next resource operation. Any other place uses the original function. Lean proves the resulting world equal to the original one at every place, even if the list of saved places is incomplete. Only the checker uses this representation. [Inventory and decision proofs](Cached.lean)

In the worker-pool example the coordinator sends one token and waits for one reply per worker. Every worker accepts the token once and sends it back. A group of `k` workers produces `k!` genuine receiver orders even after exit permutations have been removed. [Runnable examples](Screen.lean)

The paired study covers 732 checks, including a 64-intermediate chain and a seven-receiver pool. An independent scheduler matches every reported tree count. [Results, raw observations and limits](RESULTS.md)

## Cost of exploring every schedule

One sender and one receiver hand off and release a single resource. Adding workers with empty bodies changes only the order of their exits. The counts cover the complete tree, including its root. Times are medians of nine fresh native checker processes, compiled with Lean 4.19.0 and its bundled C driver at `-O3`, pinned to logical CPU 84 on an Intel Xeon Platinum 8573C. The timer covers `closedAt`, including local checking and creation of the initial world. Counting the tree, compiling the checker and starting the process are outside the timer. These are protocol-analysis timings. [Individual observations](baseline.tsv) · [Timed witness and independent tree walk](Screen.lean)

| Empty workers | States visited with repetition | Completing schedules | Median check |
| ---: | ---: | ---: | ---: |
| 0 | 15 | 4 | 0.029 ms |
| 1 | 80 | 24 | 0.107 ms |
| 2 | 525 | 168 | 0.669 ms |
| 3 | 4,044 | 1,344 | 5.452 ms |
| 4 | 35,531 | 12,096 | 52.495 ms |
| 5 | 349,560 | 120,960 | 556.151 ms |

With `k` empty workers the four base orders each admit `(5+k)!/5!` interleavings. This reference checker works as an oracle for small protocols. Its cost makes it unsuitable as the default admission rule for general worker groups.

The original 72 observations used the reference checker at `af48c015`.

## Verify the counts or measure the checker

From `core/`, check the recorded comparison with Python 3. The independent scheduler reconstructs each search tree and checks the decision and five counts before printing the paired timing summary. The timings come from the input table. [Recorded study](RESULTS.md) · [Expected summary](results/summary.tsv)

```sh
study=design/protocol-obligations/closed-jobs
python3 "$study/summarize.py" "$study/results/comparison.tsv"
```

For fresh timings, run the [producer](replay.py) from `core/` on Linux with `taskset`, `lscpu` and the [pinned toolchain](../../../lean-toolchain). It needs the toolchain's `lean` and sibling `leanc`. It builds all three methods in temporary storage and pins each checker process to the first available CPU by default. Use `--cpu` to select a logical CPU.

```sh
study=design/protocol-obligations/closed-jobs
out=$(mktemp -d)
python3 "$study/replay.py" --lean "$(lean --print-prefix)/bin/lean" --out "$out"
python3 "$study/summarize.py" "$out/comparison.tsv"
```

Inspect `corpus.tsv` for decision agreement, `comparison.tsv` for per-process observations and `bounded.tsv` for the separate time-limited trials. The output directory also contains the proof log and command ledger. Compare runs using the timing boundary and host details in the [reproduction notes](RESULTS.md#reproduction-and-scope).
