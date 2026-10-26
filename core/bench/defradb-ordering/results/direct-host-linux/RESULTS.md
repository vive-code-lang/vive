# Direct Rust host integration

The public `nativeRust` compiler emits the ordering decision as safe Rust over
DefraDB's existing `OrderBy` and `IndexDescription`. The integration patch in
`../../integration/direct/` uses static field projections and inlines both
the public Rust helper and its adapter. There is no packing, schema cache,
allocation, foreign-function call or fallback to the original decision.

The pinned DefraDB revision is
`76e33a06a85d4e5108a59f2aac92070df70e51de`. The measured decision source is
`host.vive`, emitted from compiler checkpoint `9e6f36f`. Subsequent compiler
changes add identifier and result-declaration checks and move the entry to
`Vive.RustHost`; they do not change this program's operations. These records
are captured measurements, not fresh measurements of every later compiler.

## Correctness and safety

The actual query-crate helper passed 251,199 original-string cases and 18
additional string cases. The initial direct integration passed 652 query
tests. The final inline binding passed seven focused root/child tests,
including tied primary keys, independently varying secondary keys, reverse
scans and mixed-direction fallback. Tests inspect source traversal and the
chosen index/direction as well as final output, so a downstream sort cannot
hide an incorrect scan.

The first helper calls and 40,000 subsequent calls recorded zero Rust
`GlobalAlloc` allocation, reallocation or deallocation attempts. Generated
helper assembly has no allocation, dynamic trait call or failed-unwrap call;
its string comparisons call `bcmp`. The separately built public-entry replay
at compiler revision `2a9bd21` reproduced the tested generated body (apart
from its first comment), rejected duplicate result slots before emitting
Rust, and exercised the documented mutable-accessor trust boundary; its
receipt is in `public-entry-replay/`.

Admission rejects invalid types, borrowed outputs and unsupported effects.
Rust enforces reference lifetimes. Host getter semantics remain trusted:
safe Rust can mutate interior state through a shared reference, whereas these
bindings are direct field reads. There is no proved correspondence between
this host backend and a host-value operational model.

## Timing scope

The captures use Rust 1.99.1, release optimization level 3, fat LTO, one
codegen unit and overflow checks. Timing runs are pinned to logical CPU 95
on an Intel Xeon Platinum 8573C shared host. Both Rust controls receive the
same public inline requirement as Vive. Build commands and their launch-time
environment are retained in `build/`.

Each repeated capture has 840 samples: root/child, 2/16 fields, five outcomes,
retained/new planner, seven rotating paired rounds and three implementations.
It measures actual `Planner::plan_with_index_info` construction and returned
plan destruction. New-planner mode additionally clones the schema and
constructs/destroys the planner. Input construction, parsing, provider and
transaction setup, document fetching and query execution are excluded.

Each process-first capture also has 840 samples. A fresh process makes one
selected plan before verification or any earlier helper/plan call. This
excludes process startup, input construction and returned-plan destruction.
Do not subtract these samples from repeated timing as a cache-cost estimate.

## Inlining result

The initial helper comparison exposed an adapter call: Rust inlined its
smaller controls but left the larger Vive helper out of line. The final
binding explicitly inlines the adapter and public helper. The generated
generic function already required inlining.

The seven-round final capture gives these separate medians:

| Retained planner, 16-field forward | Original Rust | Short-circuit Rust | Vive |
| --- | ---: | ---: | ---: |
| Root | 10.123 us | 10.618 us | 10.348 us |
| Child | 33.234 us | 35.088 us | 33.073 us |

Paired ratios are different statistics; see the raw samples and summaries.
No cell is slower than either control in every paired round. That observation
does not establish equivalence. The exact pointwise order-statistic bounds in
`planner-inline-uncertainty.json` and `planner-inline-first-uncertainty.json`
are too wide to establish a 5% slowdown bound for most representative cases.
The exploratory seven-round captures remain separate from the subsequent
fixed cohorts.

## Fixed 31-round cohort

`planner-inline-extended-results.json` retains all 3,720 repeated samples
(40 cells, 31 rounds, three implementations). The separate first-plan capture
retains 372 samples for the four 16-field forward cells. Both use the same
saved binaries as the final inline capture.

The preexisting one-sided order-statistic analysis reports a pointwise upper
bound on each population median ratio. At 31 pairs its coverage is 96.46%
under the stated sampling assumptions. For the selected forward cases:

| Repeated 16-field forward | Control | Median ratio | Upper bound |
| --- | --- | ---: | ---: |
| Root, retained planner | Original Rust | 1.0080 | 1.0490 |
| Root, retained planner | Short-circuit Rust | 1.0167 | 1.0372 |
| Root, new planner | Original Rust | 1.0128 | 1.0670 |
| Root, new planner | Short-circuit Rust | 1.0197 | 1.0399 |
| Child, retained planner | Original Rust | 1.0035 | 1.0289 |
| Child, retained planner | Short-circuit Rust | 1.0064 | 1.0408 |
| Child, new planner | Original Rust | 1.0059 | 1.0298 |
| Child, new planner | Short-circuit Rust | 0.9992 | 1.0400 |

Seven of these eight repeated comparisons, and all eight selected first-plan
comparisons, meet the working 1.05 upper-bound criterion. Root/new-planner
against original Rust remains unresolved. Across the full repeated matrix,
73 of 80 comparisons meet it; the remaining seven are retained in the JSON.
A small slower cell also remains: child/16-field/direction-rejection with a
retained planner against short-circuit Rust has a median ratio of 1.0098 and
a two-sided interval [1.0012, 1.0359].

`fixed31-two-sided/` retains the independent two-sided analysis. Its wider
97.06% central intervals leave three of the eight selected repeated
comparisons unresolved. This differs from asking for a one-sided upper
bound; neither method is a joint guarantee across workloads. No interval
establishes a greater-than-5% slowdown for the selected cases.

A final independent, fixed 61-round repeated cohort was declared before
inspection, on unchanged binaries and the full matrix. It will remain
separate from the 7- and 31-round captures. Further repetitions will not be
selected to turn an unresolved result into a claimed win.

## Helper diagnostics

`helper/` retains default, forced out-of-line and fully inlined comparisons
on the actual Rust types. Fully inlined two-field forward/reverse cases beat
both controls in all nine pairs; 16-field ranges overlap. Forced out-of-line
16-field matches regress. Exported text is 403 bytes for Vive versus 233 for
original Rust and 257 for the short-circuit control. The generated body has
duplicated loop versions; these symbol sizes are not the inlined loop sizes.

An exploratory checked-prefix formulation reduces the symbol to 221 bytes
but does not consistently improve timing. It is not adopted. Code placement
and inlining affect rankings, so symbol size and comparisons between separate
executables do not establish an intrinsic per-instruction cost.

Recompute paired uncertainty with:

```sh
python3 core/bench/defradb-ordering/paired_summary.py \
  core/bench/defradb-ordering/results/direct-host-linux/planner-inline-results.json \
  /tmp/vive-paired-summary.json
```

Bounds assume independent, stationary continuous paired ratios. They are
pointwise, not simultaneous across workloads. A shared host may violate those
assumptions. These measurements cover this planner component, not database
throughput, deployment size or universal Rust parity.
