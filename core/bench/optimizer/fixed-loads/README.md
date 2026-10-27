# Fixed-index word reads

Ordinary `span.load`, `owner.load` and `ref.load` share a lowering for consecutive instructions that read the same descriptor at literal indices. Each success must lead to the next instruction, and the reads must share a failure target. In the general case the emitter compares the largest index with the length once. If the comparison succeeds, it performs the reads in source order. On a short input the original checked instructions preserve earlier writes and take the original failure edge. Branches can still enter an interior instruction by its original label.

When the indices also increase by one and every assignment replaces the same word, at most one read is observable. If the first index is out of bounds, the destination keeps its prior value. If the input ends partway through the run, the destination receives the last readable word and control takes the failure edge. A complete run reads its final element and continues normally. The emitter uses the descriptor named in the checked group for every bound and load. Discovery happens during emission. A group needs at least three instructions. The emitter caps duplicated loads at sixteen and consecutive overwrites at sixty-four.

`Chain.exec_eq`, `Chain.overwrite_eq` and `Chain.overwrite_short_eq` in [LoadRuns.lean](../../../Vive/Values/Optimize/LoadRuns.lean) relate those choices to the reference machine with the same remaining fuel, memory and continuation stack. The C tests exercise the emitted program at a protected page boundary, including nonzero offsets, shared storage with different lengths, a maximum unsigned index, nested faults, allocator refusals, owner release order and entry directly into a group. The 67-read case crosses the 64-read cutoff and has one head and seven interior entries.

Run from `core` with the repository's Lean toolchain on `PATH`.

```sh
lake build
lake env lean Audit.lean
CC=gcc python3 bench/optimizer/fixed-loads/check.py --reference
CC=clang python3 bench/optimizer/fixed-loads/check.py
CC=gcc python3 bench/optimizer/fixed-loads/check.py --sanitize
CC=clang python3 bench/optimizer/fixed-loads/check.py --sanitize
```

[Measured results](RESULTS.md) include the empty-input cost and separate Rust and C++ controls.

The timing driver takes two built Core directories and a DefraDB port directory containing `native_query/borrowed.vive`. It checks the digests against a separate model and verifies equal public entry addresses modulo 64 at three placements.

```sh
python3 bench/optimizer/fixed-loads/measure_fixed.py \
  --parent "$PARENT_CORE" --candidate "$CANDIDATE_CORE" --ports "$PORTS" \
  --parent-revision "$PARENT_REV" --candidate-revision "$CANDIDATE_REV" \
  --port-revision "$PORT_REV" --cpu "$CPU" --out "$OUTPUT"
```
