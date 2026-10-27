# Cost of checking closed worker groups

On the two-worker handoff with five additional empty workers, checking all physical schedules took a median 570.818 ms. Skipping empty exits took 20.686 µs. Saving mailbox inventories as well took 29.282 µs. All three checks accept exactly the same groups under the single-resource model. The language frontend can reuse the decision for every fresh identity. [Equivalence proof](Reduced.lean) · [Inventory proof](Cached.lean)

## Measured examples

These are median times to check one protocol in a native executable built from the pinned Lean toolchain. There are 12 observations per measured cell. A dash means the arm was outside the paired cohort.

| Protocol | Full search | Skip exits | Skip exits and save inventories | Effectful terminal orders |
| --- | ---: | ---: | ---: | ---: |
| Handoff | 30.906 µs | 16.978 µs | 25.100 µs | 1 |
| Handoff with 5 empty workers | 570.818 ms | 20.686 µs | 29.282 µs | 1 |
| Handoff with 512 empty workers | — | 1.123 ms | 1.342 ms | 1 |
| Relay with competing final receiver | 2.641 ms | 82.883 µs | 49.611 µs | 1, plus 1 stranded |
| Relay with distinct final mailbox | 2.743 ms | 78.377 µs | 45.082 µs | 1 |
| Chain with 3 intermediate workers | 2.514 s | 396.245 µs | 67.972 µs | 1 |
| Chain with 6 intermediate workers | — | 113.292 ms | 145.196 µs | 1 |
| Chain with 64 intermediate workers | — | — | 31.466 ms | 1 |
| Pool with 2 receivers | 42.699 ms | 698.527 µs | 68.314 µs | 2 |
| Pool with 3 receivers | — | 85.230 ms | 192.254 µs | 6 |
| Pool with 7 receivers | — | — | 271.864 ms | 5,040 |

In the competing relay, physical exits expand one completing effectful trace into 28 physical schedules. Both searches find the extra schedule in which the third worker consumes the first delivery and strands the other two. They refuse the group even though its resource reached cleanup. The distinct-mailbox relay has no stranded schedule. [Exact paths](ClosedJobs.lean)

A saved inventory costs time on short paths. For the plain handoff, the paired saved/unsaved median ratio was 1.481 with an interquartile range of 1.446–1.600. For the chain with six intermediate workers the ratio was 0.001275 [0.001262, 0.001338]. Both methods visited the same 16 nodes of that chain. Saving inventories changes the cost of reading the functional scheduler state. Both methods explore the same worker choices. [All cell summaries and paired ratios](results/summary.tsv)

Each receiver in the pool takes one token and replies to the coordinator. Any receiver that has yet to participate can take the next delivery. At seven receivers, the reduced check still visits 54,798 nodes and has 5,040 successful orders. Reducing this further by treating certain workers as interchangeable would require a proof that permuting their identities preserves the scheduler transitions and the property being checked. [Worker-pool source](Screen.lean) · [Symmetry reductions in model checking](https://www.cs.cmu.edu/~emc/papers/Conference%20Papers/Symmetry%20Reductions%20in%20Model%20Checking.pdf)

## Reproduction and scope

Source `3bf186376a092f7d7cb778f2c7a785b2bfb1cd2c` was clean when the run started. Seven project modules were freshly built with Lean 4.19.0 and its bundled Clang 15.0.1 at `-O3 -DNDEBUG`. All three methods are in the same executable. Each observation starts a new process pinned to logical CPU 84 on an Intel Xeon Platinum 8573C. The timer covers local ownership checking, constructing the worker world and checking the protocol. Compilation, process startup and a second walk that counts all branches are outside the timer. The measured operation is protocol analysis on this host. Native worker execution, application binary size and end-to-end frontend costs require separate measurements. [Runner](replay.py) · [Command and process ledger](results/commands.jsonl.gz)

The 12 blocks rotate the shape order, alternate its direction and balance method order within each shape. The requested resource IDs 0, 19 and 1,000,003 each appear in four blocks. Full search times the requested ID. Both reduced methods time the formal ID 0, as a frontend would. Their separate tree walks use the requested ID. The proof establishes equal decisions for every ID. The full comparison has 732 observations over 61 method/shape cells. A separate decision-only screen gave each process six seconds. All three full-search runs of the three-receiver pool and all three uncached reduced runs of the four-receiver pool timed out. The uncached eight-intermediate chain completed in 5.301–5.463 s. The original nine-block, 72-observation `af48c015` study is separate. [All observations](results/comparison.tsv) · [Time-limited runs](results/bounded.tsv) · [Original reference cohort](baseline.tsv)

The independent Python scheduler stores a tuple of program counters and the current token owner. It reproduces all five tree counts and the decision in every measured row. It independently checks the factorial count for both the handoff’s empty exits and the pool’s receiver orders. A separate native enumeration compared all three decision functions on 30,783 templates with one to three workers and up to two instructions per worker. Local ownership checking admitted 171. The closed policy admitted 13. All three decisions agreed on every input. [Independent model and analysis](summarize.py) · [Native corpus results](results/corpus.tsv) · [Lean axiom reports](results/proof.txt)

Reproduce from `core` with the pinned toolchain on Linux.

```sh
python3 design/protocol-obligations/closed-jobs/replay.py --lean "$(command -v lean)" --out /tmp/vive-closed-results
python3 design/protocol-obligations/closed-jobs/summarize.py /tmp/vive-closed-results/comparison.tsv
```
