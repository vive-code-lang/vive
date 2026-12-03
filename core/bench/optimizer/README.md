# Default Core optimizations

Run commands in this guide from `core/`. For maintained performance comparisons, use the [benchmark suite](../../../benchmarks/README.md) from the repository root. Fixture-specific guides below retain their own qualification boundaries.

The Core optimizer runs on checked procedures at their original block positions. Services, callable C entries and read-only Rust exports consume its results. `nativeC reference` executes the original checked graph. [Pass pipeline](../../Vive/Core/Optimize/Pipeline.lean)

Inspect loop selection from the `core/` directory with the same root and target as the export.

```sh
lake exe vive loops ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive pcm_packet --proc pcm_16_ll --target c
lake exe vive loops tests/integration/checked_optimizer/hosts.vive scan_status --target c --goal size --json
```

Each worker profile reports source locations and checked PCs, induction and access facts, exit bindings, candidate costs, and the selection decision. The export root determines the reachable specializations and ABI. `--proc` accepts a source procedure, a typed instance such as `name<word>`, or its concrete symbol. Omit it to inspect every prepared worker. JSON includes the source-to-symbol mapping and distinguishes an export rejection from a requested instance outside that root. Saved work, setup and growth are selection estimates. Use the [performance suite](../../../benchmarks/README.md) for compile and native execution clocks.

For a missed loop transformation, start at `plan.regions[].facts.effects`. Its `during` footprint includes effects on returning, faulting and divergent paths through callees. Its `continuing` footprint covers edges that stay inside this loop. A span's `stableExtent` means its length survives those edges. Its payload can still change. The first ordering `barrier` identifies the checked operation and source line where a transformation must preserve an observable effect.

To see how several stores become one lane plan, run `lake exe vive loops tests/integration/typed_lanes/maps.vive scatter --json`. The offer’s `laneOutput` lists its fields in source order, including their byte offsets and layouts. Its `width` includes padding between the first and last field. Its `separation` rules explain how each read can coexist with the written record, through a backing proof, admitted byte loans, independent records within the same view, or a runtime check over a group or the fitted prefix. The emitter uses these rules to generate the guards. For subsampled inputs, `samplePeriod` gives the number of iterations grouped to reuse each sample.

For a worker that requests target arithmetic, `arithmeticRegion` reports whether the native planner can take that path after checking the shape of the inputs. Each site identifies the permitted arithmetic or the operation that prevents the transformation. Compare `integer_projection` and `signed_samples` in [the arithmetic fixture](../../tests/integration/ambient_region/integers.vive).

In JSON, `affineAssessments` lists each projected axis, its upper bound, and the original access coefficients. It also explains whether adjacent stages can fuse while preserving their inner reductions. Inspection checks tile and interchange legality even when the compiler keeps an already contiguous traversal on cost grounds. `offers` lists the alternatives scored during the actual export.

`baseAccessFacts` identifies accesses proved from checked entry windows before any loop guard. `storageFacts` gives the geometry guard for a hash-table directory read. The independent analysis follows the mask, the original borrowed tables, and each successful cell lookup on the checked graph. `nonzeroLink` means the index came from a nonzero directory link. The generated code still checks capacity and occupancy at `checkedCell`. When `readAhead` is true, a successful checked borrow lets the worker load the next link before comparing the current key. Each path to the next probe must use that exact address. Loop inspection examines the collection’s constructors and mutations and reports why they cannot establish occupancy.

A selected C `span` offer tests the whole range on entry and shares one loop body between fitted and short inputs. Its `preflight.sites` lists the accesses covered by that test and their original success and refusal edges. In the eight-bit Sobel row, it covers three top-row reads, two middle-row reads and three bottom-row reads. The destination write already has an ordinary bounds proof.

| What the compiler knows | What changes in the native program |
| --- | --- |
| A word has the same wrapping value on every incoming edge. | Substitute the value in arithmetic, sizes and indices. Fold comparisons and omit blocks whose incoming edges cannot execute. |
| The descriptor covers the complete access width on every incoming path. | Emit the load or store without another bounds branch. Joins intersect facts. A change to the owner or index can invalidate the proof. |
| A checked read succeeds and another unsigned cursor stays at or below that index. | Keep the read's failure edge and omit a redundant check on that owner's next access. The proof follows assignments, comparisons and nonwrapping increments around the loop. |
| An equality-terminated scan starts at or below a stop word that fits its owner. | [Guard the range once on entry](range-version/README.md). In the guarded copy, the compiler removes bounds checks proved across all loop backedges. |
| A short loop body repeatedly indexes owners under the same word comparison. | Specialize the covered iterations and return to the original header at the first uncovered index. Stable owners acquired before the loop can use a local pointer and length. [Loop specialization](loop-version/README.md) |
| A successful load or store supplied the same cell value and its carrier still holds it. | Read the carrier. A store to an independently owned buffer can preserve the fact. Calls preserve it when their write footprints exclude the owner, index and carrier. Joined workers contribute the effects of their actual slots. |
| An owner is live at entry and keeps its allocation and extent throughout the procedure. | Capture its backing pointer and length once. An empty owner still takes the checked failure edge on access. |
| Two copy ranges belong to distinct owners or are provably disjoint in one owner. | Emit `memcpy`. Possible overlap uses `memmove`. Both paths check offsets and counts before forming pointers. |
| No reachable `save` can reach a bank through a call, fork or move. | Skip its scratch cleanup and take the failure edge of an empty `restore`. Other rows still release their owned storage. |
| A `save` goes directly to a `restore` of that same row. | Assign the saved value at the pushing edge, so the pair needs no heap node. Preserve older saved words and handle any other edge entering the restore. |
| A runtime call can see a word address, but the caller retains part of its frame. | Keep private words in the caller. Pass mutable word and owner locations directly, and pass read-only inputs by value when their use allows it. |
| A call or library operation appears only in unreachable blocks. | Prune after scalar and memory rewrites, then refine the graph for empty restores and known fork outcomes. Select runtime adapters from the final reachable code and the entry's declared grants. |
| Every incoming path leaves a vacant slot in a compaction cursor. | Keep the value in that slot without repeating the vacancy check. [Selector](../../Vive/Core/Optimize/Compaction/Vacancy.lean) · [Reference proof](../../Vive/Core/CursorVacancy.lean) · [Ownership cases](../cursor-vacancy/README.md) |
| Every incoming path proves a compaction cursor is exhausted at a close. | Return its existing storage at the kept length. [Selector](../../Vive/Core/Optimize/Compaction/Close.lean) · [Reference proof](../../Vive/Core/CursorClose.lean) |

Lean checks the scalar rewrite against standard-machine dispatch, including its result and shared state. The bounds and forwarding analyses justify each decision over every modeled visit to that instruction. The solver checks the entry and all incoming edges before using a result. An exhausted analysis retains the checked operations. Native pointer representation, the C runtime and the host compiler remain trusted. [Shared analyses](../../Vive/Analysis) · [Scheduler proofs](../../Vive/Model/Optimization) · [Worker emitter](../../Vive/Core/Native/WorkerBody.lean)

The same final graph determines whether a word-buffer export needs a library. For example, proving a second load cannot fail may disconnect the only FIFO call. An alternate path to that call still makes the export ineligible. A known failing fork child fixes the continuation but the active sibling still runs, writes its result and releases its owner. Removing the last path to a `save` can make a different bank's `restore` provably empty on a later pass. [Final graph and closure proof](../../Vive/Core/Optimize/Calls.lean) · [Export regressions](reach-memory/check.py) · [Fork regressions](reach-fork/check.py)

The compiler tracks which banks can hold saved words across actual-to-formal bindings, slot moves and each procedure’s control flow. Private banks start empty. A failed restore empties only its own row. Cleanup empties every row. The original stress study resolved 256 dependent restores in one analysis. Its measured compiler revisions took 81.58 ms and 25.61 ms with identical emitted C. The study’s original control took 20.09 ms on that input. [Proof](../../Vive/Model/Optimization/ScratchReach.lean) · [Measurements and controls](scratch-reach/RESULTS.md)

On macOS, `make test-core-loops PYTHON=python3` sets the deployment target for a fresh link with the pinned Lean toolchain. To build the executables directly on the M5 development host, run `MACOSX_DEPLOYMENT_TARGET=14.0 lake build vive nativeC` from `core/`.

## Native measurements

Each number is the median of 24 paired ratios of elapsed time. Smaller is faster. The baseline is `7eaff40` and the measured candidate is `03cc107`, before the later changes to procedure reachability and loop bounds. All four builds targeted x86-64-v3 on one Xeon Platinum 8573C core. The timed work includes allocation, computation and cleanup. Process startup and digest checking are outside the clock.

| Workload | Candidate / original Vive | Candidate / Rust | Candidate / C++ |
| --- | ---: | ---: | ---: |
| Prefix, 32 words | 0.952 | 0.974 | 0.968 |
| Prefix, 4,096 words | 0.827 | 1.001 | 1.000 |
| Prefix, 131,072 words | 0.872 | 1.003 | 0.996 |
| Long table walk | 0.993 | 0.995 | 1.000 |
| Growing vector, 65,536 elements | 1.002 | 1.153 | 0.674 |
| Growing deque | 1.013 | 1.473 | 1.288 |
| Growing map | 0.997 | 1.333 | 0.558 |
| Reserved vector | 1.010 | 1.069 | 1.076 |
| Reserved map | 1.007 | 1.733 | 0.430 |

The prefix program computes wrapping sums in place and digests them in reverse. Its C++ and Rust controls take a bounded mutable slice and reproduce the partial-update failure path. Short and long walks have different iteration counts. All five container runs include the collection's full lifecycle and check a separate model. The collection controls exercise each language's own standard-library data structure. The records include flags, exact sizes, paired dispersion and raw timings. [Prefix and walk](results/ordinary-linux.json) · [Raw samples](results/ordinary-linux.tsv) · [Collections](results/collections-linux.json) · [Raw samples](results/collections-linux.tsv)

At `7cc9b0e` the prefix and collection programs emitted identical C to `03cc107`. The table walk lost its fill-loop bounds check, kept the check on the dependent read, and used 374 application instruction bytes compared with the original 497. Its long-run time was 1.000× the original, 1.003× Rust and 1.001× C++. [Final measurement and reuse by program](results/README.md)

At `0d2ad30`, a reserved-map lifecycle took 3.137 ms in Vive, 2.298 ms in Rust with the same table layout and operations, and 1.805 ms with Rust's standard `HashMap`. The matched implementations agreed on every word of the released table and all 178 collision and churn operations. A repeated lookup accounted for most of Vive's simulated instructions. Reusing its result in one measured case reduced time by 16%, but a changed key or modified table invalidates that result. [Map controls, profiles and experiments](map/README.md)

A separate synthetic loop isolates forwarding. With all other emitted statements held fixed, the optimized loop executes one indexed read per iteration in place of three. Whole-call time fell by 51% at 4,096 words and 22% at 131,072 words. [Isolated comparison, source and raw samples](forward-loads/README.md)

An independent application author wrote a run-compaction procedure that compiled on its first attempt, before seeing optimizer results. With the source frozen, `6360df0` cut runtime by 4–8% against the original Vive compiler. Rust still led on all six payloads. [First draft, correctness oracle and timings](holdout/README.md)

The cursor analysis removes a further store check from that same source and from a stable odd-value filter. It can prove that a write cursor stays behind a read cursor even when only some iterations write. [Cursor bounds, control-flow proof and regressions](cursor-bounds/README.md)

The compiler remembers up to 32 owner facts per control-flow edge. On a 1,024-arm join, the unbounded prototype took 12.08 s to compile, the bounded pass took 144 ms and the original compiler took 142 ms. A single known allocation still proved all 1,025 accesses in that program. With a different unknown-range write on each arm, the bounded pass took 206 ms and kept the check on the final reread. [Scaling inputs and results](scaling/RESULTS.md)

Preserving caller-owned rows removed a bounds check and a cell reload that survived Clang `-O3` in a histogram loop. Across 48 timing pairs its runtime showed no consistent improvement. When a callee replaced a prefix owner or changed the index or cached word in its prefix, the compiler retained the load. [Histogram and invalidation cases](call-effects/check.py)

Replacing an adjacent save and restore removed 1,024 heap allocations and frees from a checked call loop. In a separate exported digest with contents supplied at runtime, whole-call time at 4,096 words fell from 41.7 µs to 5.37 µs. Empty inputs took approximately the same time on both compilers. Both versions rejected a truncated input without writing the output. [Runtime-input benchmark](saved-words/bench.py) · [Paired samples](saved-words/timings.tsv)

## Reproduce

Run from `core/` with its pinned Lean toolchain and system C compiler. The first runner checks arithmetic, callbacks, bank identity, channel history, allocation failure and overlapping copies. The specialized runners exercise each pass against the original Core machine, including failed accesses and refused growth.

```sh
lake build nativeC
python3 bench/optimizer/check.py
CC=gcc python3 bench/optimizer/check.py --sanitize
for pass in bounds constants descriptors forward-loads scratch reach call-effects saved-words reach-memory reach-scratch reach-fork scratch-reach cursor-bounds; do
    python3 bench/optimizer/$pass/check.py
done
python3 bench/collections/check.py
```

Build the baseline `nativeC` and retain the runtime headers and sources from that revision. Supply a CPU available on the measurement host and use separate output directories for the two suites. Both scripts validate results before timing.

```sh
python3 bench/optimizer/bench.py --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" \
  --candidate .lake/build/bin/nativeC --cpu "$CPU" --cycles 6 --out /tmp/vive-prefix
python3 bench/optimizer/containers.py --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" \
  --candidate .lake/build/bin/nativeC --cpu "$CPU" --cycles 6 --out /tmp/vive-containers
```
