# Checking progress in a closed worker group

The existing job checker tracks who can send, receive, and release a resource. A locally accepted worker can send its owner to mailbox 5 and then wait forever for it on mailbox 6. This experiment adds a source-level check a library can request when it controls all workers of a finite group. [Local job checker](../../../Vive/Transfer.lean) · [Scheduler](../../../Vive/Concurrent.lean)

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

The original 72 observations used the reference checker at `af48c015`. The current runner rebuilds all three methods from fresh imports, checks a short-program corpus, and compares the algorithms on handoffs, relays, chains and pools. On Linux, run from `core` with the pinned toolchain.

```sh
python3 design/protocol-obligations/closed-jobs/replay.py --lean "$(command -v lean)" --out /tmp/vive-closed-results
```
