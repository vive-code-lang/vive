# A library-defined borrowed byte window

At source `b8c1460222c4776a5280c7841e12f22d594476f2` (tree `642ab775848136f6ae0fcb5d6b12834787f6db76`), `WordByteWindow` uses existing private records and slice anchoring. The library establishes byte bounds and interpretation. The compiler preserves the value's dependency on its exact source slice. This manual source review found no counterexample in the constructor, nested bounds, prefix reads, whole-word projection and loan paths below.

The source component trees are compiler `d4706d84a3af73f948462195842c96edf3b43fb0`, runtime `4c6e329ba6bd8d31257943b04ff837019ef338a0`, and stdlib `ca7de5cad1085b3f45760c285059f384f55774cc`. The compiler and runtime are unchanged from the supplied `4227b3b3abfc7208b60962c7b0473491653d1e58` base. No `WordByteWindow`-specific compiler rule was added.

## The library establishes the range

The actual declaration in `core/std/word_byte_window.vive:5` is:

```vive
private record WordByteWindow anchored slice<word> first:word count:word
```

An instance names its input view, for example `view:WordByteWindow@words`. `word_byte_window` takes an initialized word slice and explicit logical byte length, start and count. The logical length is the caller's chosen extent; this raw constructor does not recover an application's string length. `byte_vector_prefix_word` and `byte_vector_find_byte` obtain that length from their private `ByteVector` before constructing the projection (`core/std/byte_vector.vive:113–165`).

The constructor checks three facts (`word_byte_window.vive:7–23`):

- `ceil(logical / 8) <= initialized_words`.
- `first <= logical`.
- `count <= logical - first`.

The ceiling is implemented as `(logical >> 3) + (logical % 8 != 0)`, avoiding a wrapping `logical + 7`. Its result fits in a 64-bit word. The `first <= logical` check precedes subtraction, so the final comparison establishes `first + count <= logical` without a wrapping addition.

Subwindows restore their parent record, check `first <= parent_count` and `count <= parent_count - first`, then store an absolute start and the new count (`34–50`). The absolute addition is bounded by the original logical length. The child is declared directly as `WordByteWindow@words`; it does not borrow its parent descriptor.

Prefix reads check width at most eight, index at most the window count, and width at most the remaining count (`62–99`). Width zero returns before any backing read. For nonempty reads, the absolute start remains within the constructor's extent. A second initialized word is read only when the requested bytes straddle the first word. The joining path has a nonzero byte offset, so its shifts stay below 64; the final mask removes bytes outside the requested prefix.

The whole-word projection computes a leading-byte count clamped to the window size, then divides the remainder into complete words and a trailing-byte count (`115–133`). It exposes complete contained words. Empty windows and empty middle slices require no element read.

The existing `core/bench/utf8-mutate/word_window.vive:4–29` is a concrete caller: it constructs a parent and child, drops the parent, reads through the child, then drops the child on both ordinary exits. Its outer caller closes the word slice before releasing its buffer (`31–45`). The ByteVector wrappers likewise close the projection, slice and backing reference in that order.

## The compiler preserves custody

The generic rules are detailed in [the anchor review](ANCHOR_REVIEW.md). They establish:

- Only a procedure from the defining module can pack or unpack this private record. It grants no readable-field access to importers.
- A scoped value's declared anchor is an exact slice slot. Move and call checks do not replace it with an equal, overlapping or empty sibling slice.
- Each live child independently retains that slice. Dropping a parent descriptor does not remove the child's dependency.
- Live loans prevent dropping or rebinding the slice and conflicting mutation or consumption of its backing. Existing certified disjoint-child operations retain their own narrower rules.
- Ordinary call exits preserve the declared dependency. Stored aggregate types cannot silently erase it.

The compiler does not interpret `first` or `count` as byte bounds. The defining module could pack incorrect scalar fields under a live slice; correctness of its public constructors and methods remains a library obligation. Anchor metadata supplies checked source identity and lifetime, rather than a runtime identity tag.

## Storage granularity matters

An edge read loads a whole initialized word and masks the result. It can physically read initialized bytes outside the logical byte window while returning only requested bytes. This API is a projection over ordinary initialized word storage; it does not establish a raw byte-pointer ABI or UTF-8 validity.

Consequently, two disjoint logical byte windows are not evidence for independent parallel writes. Their edge reads can touch the same physical word, and both descriptors retain the original slice loan. Library scalar bounds do not grant a compiler-certified partition or change dispatch admission. This matters when using packed storage for database keys, documents and query buffers.

The design lesson for a database cursor is the same separation of responsibilities: generic language rules can preserve a cursor's dependency on a longer-lived resource, while the database library defines its range, state transitions and operation results. A foreign transaction's native release behavior still belongs to the selected resource/provider interface; this byte-window implementation does not supply it.

## Evidence and limits

The review read immutable Git source, including the generic checker paths, and used Git component identities. It ran no compiler, checker, exporter, proof, native program or benchmark. `WordWindow.lean` contains source-level extent and lane-mask arguments; this review did not execute them. Xatu's finite runtime comparisons and later selected-normal qualification have their own issuer records.

Literal substring matching, its cost study and the unrelated shifted-equality optimization are outside this bounded review. The findings do not establish native lowering correctness, foreign-provider lifetime behavior or an owning Rust-host ABI.
