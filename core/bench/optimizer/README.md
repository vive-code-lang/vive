# Default Core optimizations

Start with a checked program and the public entry that its caller uses. The entry determines which helpers are reachable and what their arguments promise. Inspect the decision for that entry, then run a fixture that exercises the original success and refusal edges. For a bug in an application, the [optimizer manual](../../tools/optimizer.md) explains how to capture the checked graph, disable a pass and reduce a failing input.

## Inspect one decision

Run from `core/` with the [pinned toolchain](../../lean-toolchain) and the [PCM packet fixture](../../tests/fixtures/media/pcm.vive). This command follows the packet export to its 16-bit sample worker.

```sh
lake exe vive loops tests/fixtures/media/pcm.vive pcm_packet --proc pcm_16_ll --target c
```

Find the loop for `pcm_16_ll`. The cursor advances two bytes per sample. The planner selects an element-counted map and prints the guards needed to use it, including that the input byte length is divisible by two and the destination fits every sample. Its identity arm requires a zero context. A short destination must still expose the writes completed before the first refusal. Read the source locations beside the refusal edges to see where this can happen. The reported saving, break-even point and code growth are estimates used in selection. [PCM worker](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/pcm/linear.vive)

A public alias can name both the root and its worker. For example, `lake exe vive loops tests/integration/loop_qualification/linear_fold.vive ieee_bits --proc ieee_bits --json` inspects the reexported `update_bits`. The report retains the requested name and identifies the defining procedure in `sourceInstances`.

Omit `--proc` to inspect all prepared workers. Use a source name, concrete symbol or typed instance such as `'copy<word>'` to narrow the report. Keep the export root, target and goal from the build you are diagnosing. These two smaller fixtures show the JSON for a size-oriented scan and a loop that writes multiple fields.

```sh
lake exe vive loops tests/integration/checked_optimizer/hosts.vive scan_status --target c --goal size --json
lake exe vive loops tests/integration/typed_lanes/maps.vive scatter --json
lake exe vive loops tests/integration/loop_affine/kernels.vive transpose_band --json
```

| Question | Where to look in the JSON |
| --- | --- |
| Which instance did the compiler inspect? | Match the requested worker in `sourceInstances` and `profiles`. A source name can select several specializations or workers from different imports. Generated helpers without a source declaration have a null `source`. Use the concrete `symbol` to select one worker. |
| Which schedule covers this loop? | In the same profile, match `plan.regions[].selectedEntries` to the `entry` of an offer whose `disposition` is `selected`. An empty list means the header stays on its original path. In `transpose_band`, both loop headers point to the outer `affine` schedule. |
| Which operation prevents moving a read? | In `plan.regions[].facts.effects`, `during` includes effects on paths that return, fault or diverge. `continuing` covers the edges that stay in the loop. The first ordering `barrier` identifies an operation whose effects must stay in order. A span with `stableExtent` can still have mutable contents. |
| Which accesses fit? | `baseAccessFacts` reports proofs available at each checked instruction. For a `span` offer, `preflight.sites` identifies accesses covered by its entry test and their original edges. |
| Can loads and stores share a lane? | The offer’s `laneOutput` lists fields and offsets in source order. `width` includes padding, `separation` explains why the reads and writes can coexist, and `samplePeriod` describes reuse of subsampled inputs. |
| Why did the planner keep this traversal? | `affineAssessments` describes access coefficients, axis bounds and legal reorderings. `plan.offers` records the alternatives actually scored. For target-specific arithmetic, `arithmeticRegion` identifies eligible sites or blocking instructions. |
| Can a hash probe read the next link early? | In `storageFacts`, `nonzeroLink` identifies an index from a nonzero directory link. `checkedCell` checks capacity and occupancy. `readAhead` requires a successful borrow and the same address on every path to the next probe. When enabled, a load without a queued link checks its index. |

## Measure how compilation scales

From `core/`, run the same table lookup with local and imported rows.

```sh
lake build nativeC
python3 bench/optimizer/scaling/run.py --cases local-rows imported-rows --sizes 128 512 1024
```

Each row refers to a named code. The program performs one indexed
read, so adding rows mainly tests how the compiler resolves names and
builds the table. The CSV gives wall time, CPU time and peak memory
for one fresh C export per sample. It excludes native compilation and
program execution.

For a bounds analysis that has to keep every check, run

```sh
python3 bench/optimizer/scaling/run.py --cases unrelated displaced scaled excluded --sizes 16 32 64 128
```

Each read gets a different caller-supplied index into the same byte
view. In `displaced`, each index advances by two. In `scaled`, each
index adds a shared base and doubles the sum. Both cases use wrapping
arithmetic. The successful reads constrain the view's minimum length,
but supply no upper bound for the next index. The `excluded` case
reads the length and rules out one value for each index. Each guard
still admits inputs past the end. Use these cases to measure how
much work the solver does before it leaves an access checked.

To measure specialization and cleanup when many borrowed rows are live, run

```sh
python3 bench/optimizer/scaling/run.py --cases borrowed-rows
```

A `static for` borrows one row per supplied key. A generic worker reads a
pixel from the selected row, then uses it to index a palette. A bad key
or short row can refuse after earlier loans have opened. The default sizes
for this case are 4, 8 and 16. Try `--sizes 16 32 64` to see whether
doubling the row count more than doubles CPU time or peak memory. Runs including
this case write C to a temporary file and report its size in `c_bytes`.

To measure the cost of planning many loops in one procedure, run

```sh
python3 bench/optimizer/scaling/run.py --cases loop-maps --sizes 8 32 128
```

Each loop reads a four-byte field, chooses between two word operations
and writes the same field. All loops use the same count. Increasing
the number of loops tests whether later accesses repeat the earlier
searches for bounds, joins and effects. Compare CPU growth and peak
memory for the full C export. The case is opt-in.

To vary the number of fields in a single loop, run

```sh
python3 bench/optimizer/scaling/run.py --cases ordered-fields --sizes 16 64 256
```

Each lap writes successive bytes and advances a cursor by the record
width. A successful store cannot prove that the next byte exists.
The planner can check one window for the entire run while retaining
the scalar path for short views. The timing covers the full C export,
including the failed scalar searches and the window proof.

For a mix of required and redundant checks on two independent views, run

```sh
python3 bench/optimizer/scaling/run.py --cases update-fields --sizes 8 32 96 256
```

This case visits a shuffled list of fields three times. It checks all
source values against a ceiling, compares them with the destination,
then updates the destination. A read can prove that a later access fits
in the same view. It says nothing about another view’s length. The
generator repeats the inline rows so older compilers can read the same input.

## Reproduce

From `core/`, run the differential fixture with Python 3 and Clang. The optional sanitizer command uses GCC with its address and undefined-behavior runtimes.

```sh
lake build nativeC
python3 bench/optimizer/check.py --backend .lake/build/bin/nativeC
CC=gcc python3 bench/optimizer/check.py --backend .lake/build/bin/nativeC --sanitize
```

The [driver](check.py) compares each generated binary with the reference interpreter and independently expected words, allocation receipts and channel histories. Cases include a refused replacement, a failing send and overlapping copies. For a specific pass, choose a fixture by the observable behavior that must survive the rewrite.

| Behavior to check | Fixture or driver |
| --- | --- |
| A header length justifies some field reads. A short input takes the original edge. | [Fixed byte offsets](fixed-byte-bounds/README.md), [fixed word loads](fixed-loads/README.md), [remaining bytes](remaining-bounds/README.md), [byte order](endian-fields/README.md), [literal fields](literal-bytes/README.md) |
| A loop guard covers a prefix. A later refusal retains earlier writes. | [Byte loops](byte-loops/README.md), [ordered cursors](cursor-bounds/README.md), [range guards](range-version/README.md), [loop specialization](loop-version/README.md), [shrinking windows](span-window/README.md), [counted loops](strip-loops/README.md) |
| A copy, fill or forwarded load preserves the bytes seen through aliases. | [Copy runs](copy-runs/README.md), [repeated stores](repeated-stores/README.md), [forwarded loads](forward-loads/README.md), [call effects](call-effects/check.py) |
| A scalar rewrite preserves high bits, wrapping or rounding at the boundary. | [Bit counts](bit-counts/README.md), [word narrowing](word-narrow/README.md), [value ranges](value-ranges/README.md), [finite fused accumulation](finite-fma/README.md) |
| Caller information changes a helper’s checks or the native entry. | [Bounds at calls](call-bounds/README.md), [literal arguments](literal-loop-calls/README.md), [entry spans](entry-spans/README.md), [result ranges](result-ranges/README.md), [address widths](address-widths/README.md), [export placement](export-placement/README.md) |
| Removing a branch changes reachable calls, scratch allocation or cleanup. | [Reachable memory](reach-memory/check.py), [forked workers](reach-fork/check.py), [saved words](saved-words/README.md), [scratch reachability](scratch-reach/RESULTS.md), [vacant cursor slots](../cursor-vacancy/README.md) |

A Lean proof states which machine steps the rewrite preserves under its hypotheses. The native comparison exercises the emitted C, runtime and host compiler on the fixture inputs. To trace a decision into the implementation, follow the [pass pipeline](../../Vive/Core/Optimize/Pipeline.lean), [shared analyses](../../Vive/Analysis), [scheduler proofs](../../Vive/Model/Optimization) and [worker emitter](../../Vive/Core/Native/WorkerBody.lean).

## Native measurements

To measure a pass on this checkout, run the [maintained suite](../../../benchmarks/README.md) from the repository root. For example, compare the same byte-sum input with the ordinary compiler in the before arm and difference bounds disabled in the after arm.

```sh
./benchmarks/bench run opt-byte-range-sum --before . --after . --after-without difference-bounds --out /tmp/vive-byte-sum
```

Inspect the generated C for both arms before attributing a timing change to a removed check. Keep the exact case, revisions, compiler flags, host and timing boundary with the result. The [byte-sum case](../../../benchmarks/cases/core/optimizer/opt_byte_sum/case.toml) defines the input and units.

The [original comparison and commands](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/optimizer/README.md#native-measurements) describe the prefix, table walk and collection lifecycles on a Xeon Platinum 8573C. The [measurement record](results/README.md) identifies which programs were remeasured at `7cc9b0e` and which reused samples from `03cc107`. The [map controls](map/README.md), [independently authored compaction](holdout/README.md) and [compiler scaling study](scaling/RESULTS.md) each have their own inputs and timing boundaries.

### Compare a normalized column fold

Does the compiler keep each column in registers across the copy, the floating-point
updates and the final NaN selection? The [caller](normalized_columns.c) measures
[`normalized_columns`](../../tests/integration/typed_lanes/maps.vive). One row
isolates the seed and final pass. Eight rows add seven ordered updates. A slowdown
specific to eight rows is a reason to inspect the [column schedule](../../design/loop-optimizer.md).
Keep this comparison separate from the suite totals.

On little-endian Linux, run from the newer checkout. Set `BEFORE` to the
absolute path of the earlier checkout and `CC` to the same GCC or Clang
executable for both builds. Each checkout needs its own built compiler.

```sh
out=$(mktemp -d)
build_columns() (
  cd "$1" || exit 1
  unset VIVE_LOOP_PROFILE
  CC="$CC" VIVE_LIBRARY_ROOT="$PWD" ./vive build-lib \
    core/tests/integration/typed_lanes/maps.vive --entry normalized_columns \
    --export-name vive_normalized_columns --opt 2 -o "$out/$2"
)
build_columns "$BEFORE" before
build_columns "$PWD" after
"$CC" -std=c11 -O2 -I"$out/after" core/bench/optimizer/normalized_columns.c -ldl -o "$out/compare"
"$out/compare" "$out/before/libvive.so" "$out/after/libvive.so" > "$out/pairs.tsv"
cat "$out/pairs.tsv"
```

The input has 1,024 or 65,536 columns of binary32 values, all 4. Before
timing each sample the caller clears the destination, warms the entry and
checks every output against 4 times the row count. Each sample processes
2²⁸ input cells. The clock covers repeated calls and their success checks
on the calling thread. The ten pairs alternate which library runs first.
Compare paired ratios for each shape and compiler. Retain the revisions,
host, compiler version, manifests and raw rows with the result.
