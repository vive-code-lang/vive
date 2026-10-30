# Optional word-window and packed-copy proofs

The reviewed replacements preserve the original statements while removing the recorded compiled-reduction dependency from three optional identities. Manual review found no weakened domain, omitted bit position or changed runtime driver. These modules live under `core/bench/utf8-mutate/`; they are separate from the root `proofs/lean/` checkpoint.

This supplements the [byte-window resource review](README.md). That review remains pinned to its original library/compiler source. The proof changes below do not change the compiler's custody rules or the library's physical word-load boundary.

## Source and evidence

| Module | Original source | Reviewed replacement | Published carry |
| --- | --- | --- | --- |
| `WordWindow.lean` | `1990e8ba4715c807f6e8ba3a34e58e31aca4e323`; identical file at replacement parent `1ba488ea99417b05e3879618f3f3cb4c1033e152` | [`9ec87d7dd8e99e93768309dd0179b0dc7e55f71e`](https://github.com/vive-code-lang/vive/blob/9ec87d7dd8e99e93768309dd0179b0dc7e55f71e/core/bench/utf8-mutate/WordWindow.lean) | The reviewed file plus one nine-line pair-lane theorem |
| `PackedCopy.lean` | `50366e5eda6089efd75780141f5b092e72ede1d5` | [`8419544760bff1fa5830e9e294261e4c881a20af`](https://github.com/vive-code-lang/vive/blob/8419544760bff1fa5830e9e294261e4c881a20af/core/bench/utf8-mutate/PackedCopy.lean) | The complete reviewed file is unchanged |

The published source is [`c6afea8742bdfa08dcacab32c2bb15c91359d45e`](https://github.com/vive-code-lang/vive/commit/c6afea8742bdfa08dcacab32c2bb15c91359d45e), tree `cb8a927a27731c867f487f015ad7c664488d71b3`. Its parents are `66e8991b15a26e318097fada438d1f34731685bd` and `58195566624e4a73916bbff7a22263f762a8a48a`. Independent Git inspection confirmed that the original `9ec`, `7005` and `841` histories remain ancestors. The published packed-copy blob is `862e44ea60850171e09d7fb8477ccfce70177c66`; the word-window blob is `0521b865cc66a5e067cc2dded847ea9be5aba3ad`.

Core and Xatu produced the axiom reports with Lean 4.19.0 and the issued `bb4a59095369dc6db7ec940e81a1f0c1b2ba0499` Core imports. DefraLens consumed the original word-window print records, the packed-copy old/new report and all seven published lane/bounds print records. DefraLens independently inspected immutable Git source and used a second manual source pass for each replacement; it did not execute Lean, the compiler, a checker, tests or native programs.

## Recorded axiom changes

Let **S** denote `[propext, Classical.choice, Quot.sound]` and **K** denote `[propext, Quot.sound]`.

| Identity | Original owner report | Replacement owner report |
| --- | --- | --- |
| `window_equal_lane` | S plus `Lean.ofReduceBool` | S |
| `packed_join_bytes` | S plus `Lean.ofReduceBool` | K |
| `packed_word_byte_equality` | S plus `Lean.ofReduceBool` | K |
| `packed_group_equal` | S | K |

The old group-equality proof already lacked `Lean.ofReduceBool`, despite using `bv_decide`. Tactic spelling alone does not determine a theorem's transitive axiom dependencies. The other four packed-copy proof bodies and their reported axiom lists are unchanged. The published new `window_equal_pair_lane` report is S; the neighboring bounds reports contain only the displayed standard axioms.

## Why the statements remain intact

The word-window replacement keeps the same arbitrary 64-bit word, requested byte, lane bound, mask formula and equivalence. For each XOR byte `x`, put `a = x & 127`. Since `a + 127` is at most 254, this addition cannot carry into the next byte. Combining its high bit with the original byte's high bit and complementing leaves the lane's high bit set exactly when `x = 0`. Private extraction/no-carry lemmas and finite kernel decisions connect that byte argument to every lane of the arbitrary word. The neighboring extent statements and runnable `main` are unchanged.

The published pair theorem extracts one bit from the intersection of two masks. It rewrites each mask bit with the unchanged lane theorem, then uses the one-bit AND/all-ones equivalence. It adds a consequence of the reviewed theorem without modifying its premises or proof.

All seven packed-copy statements are preserved. The three changed proofs have these source arguments:

- `packed_join_bytes` compares every output bit of the two shifted words with the corresponding bit of their concatenation. Below `8*k`, the bit comes from `lo`; at or above it, the bit comes from `hi`. At `k = 0`, both sides equal `hi`. At `k = 7`, bits 0–55 come from `lo` bits 8–63 and bits 56–63 from `hi` bits 0–7.
- `packed_word_byte_equality` chooses byte start `(i / 8) * 8` for arbitrary `i < 64`. Equality of that byte gives equality at offset `i % 8`; their sum is `i`. Thus the eight extracts recover all 64 original bits.
- `packed_group_equal` composes OR-equals-zero with the two XOR-equals-zero equivalences. Its universal four-word conclusion is unchanged.

These are logical `BitVec` statements, including its total shift semantics. Native shift instructions, C rendering, compiler correctness and foreign memory validity require their own source/runtime correspondence. The optional identities do not turn a logical byte window into a narrower physical loan or a permission for concurrent writes.

## Use in language design

The compiler enforces the generic privacy, anchor and loan rules described in the resource review. The standard library defines byte indices, extents, masks and the arithmetic that makes those operations correct. Optional library proofs can establish those formulas without adding a database-specific compiler primitive. Their trust record should identify the exact theorem statements, imported proof environment and transitive axiom lists.

Runtime qualification remains Xatu's measured library source `a6fa16c9da3e8811911923cbf9ff22ea0d97d4ca` on the actual `bb4a` issuer identified above. Publication at `c6` and this source review establish retained source and proof boundaries; they do not constitute another runtime or performance measurement.
