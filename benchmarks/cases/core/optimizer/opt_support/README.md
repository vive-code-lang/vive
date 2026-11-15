# Core optimizer microbenchmarks

From the repository root, run `./benchmarks/bench check opt-checked-byte-add-full` to check this workload or `./benchmarks/bench run opt-checked-byte-add-full` to time it. Maintained shapes: `opt-checked-byte-add-full`, `opt-checked-byte-add-middle`, `opt-byte-range-sum`, `crc32-short`, `crc32-blockstore-frame`. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

Run from the repository root. `./benchmarks/bench list` prints case names, units and the operation each case models. Check one case or run a group with a shell-quoted pattern.

```sh
./benchmarks/bench check opt-weave-balanced
./benchmarks/bench run 'opt-split-*' --before /path/to/pre-unification/vive --out /tmp/vive-split
./benchmarks/bench diagnose opt-split-refusal --out /tmp/vive-split
```

Each native kernel is compiled separately. A common driver prepares the same seeded input for each arm, checks its return, relevant output bytes and failure state, then measures repeated calls through the public symbol. Reported units reflect the work actually done in the selected shape. A short destination, for example, can leave a valid prefix and a refused result; use the case's own unit rather than assuming every source word was written.

| Case prefix or name | Work represented by a call |
| --- | --- |
| `opt-weave-*`, `opt-split-*` | Interleave two checked views, or split into two outputs. Balanced/tail and complete/refused shapes preserve ordering and partial writes. |
| `opt-prefix-digest`, `opt-saved-digest`, `opt-mirror-digest` | Fold a 256-word owned payload. The three programs exercise ordinary traversal, a saved word and scratch forwarding respectively. Their private input copies and disposal are included in every arm. |
| `opt-transform-*`, `opt-span-window` | Transform two owned buffers, including a short second owner, or search a shrinking window after allocating and initializing 256 words. A window call contains eight search probes and a separate final-index load. |
| `opt-byte-range-sum`, `opt-narrow-rolling`, `opt-linear-byte-fold` | Read 128 bytes under a range guard, call a private narrow-word worker on both exits, or fold bytes through a checked GF(2) table. |
| `opt-ascii-*` | Scan through 96 accepted bytes or the eighteenth byte, which ends the run. The first destination byte, final byte and cursor make mismatches and short views observable. |
| `opt-byte-equal`, `opt-byte-mismatch-*` | Compare 128-byte text slices. Equal, first-byte mismatch and last-byte mismatch have separate results. |
| `opt-byte-order-*`, `opt-word-order-*` | Order four real 40-byte DefraDB keys or equal-prefix keys of different lengths. The first family uses the archived scalar loop. The second uses the standard library's big-endian word groups and byte tail. |
| `opt-identity-copy`, `opt-pcm24-swap`, `opt-xor24-map` | Copy captured bytes, permute 64 packed WAVE samples, or apply a captured 24-bit mask while permuting them. The drivers check writes and refusals. |
| `opt-count-zeroes`, `opt-literal-branch` | Count leading/trailing zeroes with two public outputs, or carry a selected word through a literal branch and join. |
| `opt-remaining-fill16`, `opt-counted-field-store`, `opt-strip-u16-dot` | Fill 128 fields under a remaining-byte bound or countdown, or combine 64 mixed-endian input pairs. The original cursor, stop reason and last loaded word remain observable. |
| `opt-ebml-f64-*` | Convert integer nanoseconds to nearest-even binary64 EBML bits. Mixed values and halfway cases check exact bit patterns against a separate integer oracle. |
| `opt-finite-fma-row` | Execute 128 finite binary32 fused multiply-adds across a two-pass row. Every arm uses the same floating-point host admission and preserves the last committed lane on partial input. |

Use the [study register](../../../../coverage/optimizer.json) to find the original application, compiler pass, native controls, longer runs and current diagnostic for each family. The [compiler and historical entrypoint tools](../../../../studies/core/optimizer/README.md) cover compilation, code size, dynamic instruction counts, reserved maps and the separate kernel DSL.
