# Linked-list iterator results

Each lifecycle builds a list of separately owned two-word payloads, moves the first quarter to the back, then applies the operation below and releases the collection. The native controls use Rust 1.88 `LinkedList` and C++ `std::list`. Recovering the remaining Vive list transfers its original arena. The Rust control collects the remaining iterator into a `LinkedList` and the C++ control drains its existing list.

| 65,536 entries | Vive / Rust | Vive / C++ | Vive / Rust outside the overlapping job |
| --- | ---: | ---: | ---: |
| Build and drop | 0.989 | 0.784 | 0.981 |
| One forward shared pass | 0.995 | 0.785 | 0.989 |
| 16 forward shared passes | 0.787 | 0.700 | 0.792 |
| 16 alternating shared passes | 1.008 | 0.883 | 1.006 |
| Consume all, alternating ends | 0.632 | 0.590 | 0.631 |
| Consume a quarter and drop | 0.948 | 0.806 | 0.955 |
| Consume a quarter, recover and drain backwards | 0.459 | 0.546 | 0.461 |

These are paired median elapsed-time ratios. The study ran 1,008 timed samples in 24 blocks per cell on CPU 34, using 4,096 and 65,536 entries. The 84 pilots calibrated a common repetition count per cell. All timed samples lasted 315–738 ms. The interpreter and all three native implementations matched the independent word digest. Separate allocator runs balanced allocations and frees. [All ratios and quartiles](iteration-results/ratios.tsv) · [Allocation audit](iteration-results/allocations.tsv)

Another job ran on separate cores from 09:49:43 to 09:52:12.094 UTC. Every original sample is retained. The last column excludes each complete cell block where any of its three arms overlapped that interval. Of 336 cell blocks, 214 remained. Near-one ratios do not distinguish a small speed difference from shared-host variation.

On the public compiler, all 1,968 shared histories and 256 allocator, fault and disposal histories per compiler passed, along with 56 interpreter frames. Consuming traversal passed 5,548 resource and 1,848 disposable histories per compiler, with 6,520 distinct Rust controls across the two workloads and 103 interpreter cases. The resource fixture rejects implicit destruction and consumption through a live view. The integrated C and whole GCC object equal the products used for timing. [Custody comparison](into_check.py) · [Reproduce the workload](iteration_study.py)

The linked-list workload was timed on F89. Its C and GCC object from this public source matched the complete products that were timed.
