# Rust text coverage

Vive stores UTF-8 text as bytes. Choose a borrowed view when the input outlives the work, or an owned string when you need to edit the text or keep it after the input is released. Ranges and search results use byte offsets relative to the view. The [Rust 1.88 inventory](#read-the-rust-188-inventory) maps familiar methods to Vive procedures at specific revisions.

## Read lines from both ends

After [building Core](../../README.md#try-it), run the line example from the repository root.

```sh
core/.lake/build/bin/vive run core/spec/examples/utf8-lines.vive
```

The input is `"x\r\né\n\nlast\r"`. LF and CRLF terminate lines. The four lines are `"x"`, `"é"`, `""` and `"last\r"`. The last carriage return is content because it stands alone. A terminal LF would end the line without adding another empty one.

The example creates a cursor with `utf8_str_lines` and clones its position. It takes the last line from the original cursor and the first line from the clone. Each line borrows the string, so the example can drop both cursors before measuring the lines. It returns ten times the last line's byte length plus the first line's byte length, or `5 × 10 + 1 = 51`. Reference prints `{"status":"ok","result":51}`. Passing a different string to advance the cursor produces the diagnostic `scoped record belongs to a different view`. [Line example](../../spec/examples/utf8-lines.vive) · [Wrong-owner example](../../bench/utf8-mutate/lines-wrong-owner.vive) · [Line implementation](../utf8_view.vive)

## Validate bytes and choose storage

| Input and goal | Procedure | Ownership and refusal |
| --- | --- | --- |
| Read an immutable byte descriptor in place | [`utf8_from_bytes`](../utf8_borrow.vive) | Validates without allocating. The resulting `BorrowedStr` is tied to that exact descriptor. Malformed input returns the valid prefix length and error length in bytes. An error length of zero means an incomplete final scalar. |
| Keep an independent copy of borrowed bytes | [`utf8_string_from_bytes`](../utf8.vive) | Validates, then copies into an owned `Utf8String`. Malformed input or refused allocation takes the failure exit. |
| Turn an owned `ByteVector` into text | [`utf8_string_from_byte_vector`](../utf8.vive) | Reuses the allocation. Malformed input returns the vector and both error lengths. `utf8_string_into_bytes` transfers the vector back out of a valid string. |

Use `utf8_as_str` to borrow a view of an owned string. Check its byte length or emptiness, test a character boundary, or take nested half-open ranges and checked splits. A raw descriptor also supports slicing and splitting without copying, and a refused range leaves the original view available. In `"xé"`, the range `[1, 3)` contains `"é"`. Offset 2 falls inside its encoding, so it cannot end a text range. Character iterators traverse from either end and yield scalars or pairs of a relative byte index and a scalar. A byte iterator can stop inside a scalar. [Owned views](../utf8_view.vive) · [Raw views](../utf8_borrow.vive) · [D57 descriptor rule](../../bench/utf8/positions.md)

Emptiness and character-boundary tests return `bool` for a string or
either view. Use them directly in `if`, `while` and `guard`. The
[prefix example](../../spec/examples/utf8-prefix.vive) starts at a byte
limit and backs up to the nearest boundary. For `"xé"` and a limit of 2,
it returns 1. The empty string has a boundary at 0.

ASCII, Unicode whitespace, literal prefix, suffix, containment and
equality tests also return `bool`, including `byte_vector_equal_range`.
A physical `call` needs a `bool` output slot. To encode the answer as
0 or 1, use `bool-word` as in the [view client](../../bench/utf8-view/client.vive).
The `valid` output of `utf8_validate` counts bytes and has type `word`.

For a byte consumer, `utf8_string_as_bytes` lends the string's entire initialized prefix and `utf8_str_as_bytes` lends the selected range. Even an empty slice retains its owner. [Byte-slice example](../../bench/owned-octets/real_string.vive)

[Byte vector queries](../byte_vector.vive) take a shared reference. For example, `byte_vector_len(&vec)` reads the byte count. To append bytes from another owner, call `byte_vector_extend_range(edit dst, &src, start, count)`. Pass an existing reference or slice directly. Only the destination needs `edit`.

Byte vectors and owned strings read their capacities, range bounds,
search keys and split limits as shared words. You can reuse them after
an edit. `byte_vector_append_word(edit dst, wire, count)` appends the
first `count` bytes of `wire`, most significant byte first. It shifts
a local copy and leaves your word unchanged.

Use `std.byte_vector` and `std.utf8` for these operations. The
[byte vector](../byte_vector_core.vive) and [string](../utf8_core.vive)
representations share their fields only with their respective sibling
modules. This lets [map queries](../map.md) validate and borrow text
without loading the operations that allocate or edit a string.

## Search, split and trim

- **Find a literal.** Test for membership, find the first or last occurrence, or split once at that occurrence. A missing position takes the ordinary failure exit. An empty pattern matches the start in forward search and the end in reverse search. Both split results borrow the searched text. Prefix and suffix tests and stripping work without allocating, even when the pattern comes from another string. [Literal search](../utf8_search.vive) · [Prefix and suffix comparisons](../../bench/utf8-mutate/README.md#split-and-literal-edges)
- **Iterate over matches.** Open a cursor with `utf8_str_matches` or `utf8_str_rmatches`. Use `utf8_matches_next` for a view or `utf8_match_indices_next` for its byte offset and view. The cursor retains both the text and pattern views. Each match borrows the text alone. A scan picks disjoint matches in its direction, so searching `"aaa"` for `"aa"` starts at byte 0 going forward and byte 1 going backward. An empty pattern visits every scalar boundary, including the end. [Match iterator](../utf8_matches.vive) · [Rust sequence comparisons](../../bench/utf8-mutate/README.md#borrowed-literal-match-iterators)
- **Split on a literal.** Choose forward or reverse traversal, a result limit, omission of a trailing empty segment, or inclusion of the separator. Each segment borrows the text. A limit of zero yields no segments and a limit of one yields the remaining view. An empty pattern separates scalars at their byte boundaries. [Split iterator](../utf8_split.vive) · [Traversal comparisons](../../bench/utf8-mutate/README.md#borrowed-literal-split-iterators)
- **Split or trim whitespace.** Unicode splitting recognizes the 25 whitespace scalars used by Rust 1.88, including vertical tab, NEL and nonbreaking space. ASCII splitting recognizes tab, LF, form feed, CR and space. Both cursors store the unread byte range. Bind a shared reference once with `using text := &backing` and pass `text` to each operation. Call `utf8_ascii_words_clone(text, iter)` or `utf8_whitespace_clone(text, iter)` to advance two independent cursors from the same position. Each can read from either end. Words and trimmed ranges borrow the original string. On an all-whitespace view, trimming the start alone leaves an empty range at the end. Trimming both ends leaves that range at the end for ASCII and at the start for Unicode. [Unicode example](../../spec/examples/unicode-whitespace.vive) · [ASCII example](../../spec/examples/utf8-ascii-whitespace.vive)

## Edit an owned string

Create an empty string or request initial capacity in bytes. Physical storage rounds up to a multiple of eight bytes. Reserving additional bytes can leave spare capacity uninitialized. Truncate at a character boundary, pop one scalar or clear the string to shorten the initialized prefix while retaining storage for later appends. Use `utf8_string_shrink_to` to set a minimum capacity or `utf8_string_shrink_to_fit` to release spare capacity down to the length. Refused resizing keeps the allocation and its bytes. [Byte storage](../byte_vector.vive) · [Truncation and reserve checks](../../bench/utf8-mutate/README.md#reserving-space-without-initializing-it)

Push or insert a typed scalar, remove a scalar and recover its value, or append, insert or replace text from a borrowed substring of another string. A scalar accepts code points through U+10FFFF outside the surrogate range. The source substring stays usable on both exits. For an append from the same string, `utf8_string_extend_from_within` checks both byte boundaries before reserving space. An invalid range or refused allocation preserves the original string. `utf8_string_split_off` creates an owned suffix and keeps the original allocation on both exits. The edit checks compare the returned value, bytes and allocation on success and refusal. [Scalar constructor](../utf8_scalar.vive) · [String edits](../utf8.vive) · [Indexed edit checks](../../bench/utf8-mutate/README.md)

For ASCII case conversion in place, transfer the string to an exclusive view of the whole text or a boundary-checked range. Call `utf8_mut_str_finish` to recover the owner. Bytes outside the range and the capacity survive the edit. General mutable borrowed string slices remain an open capability. Conversion from a shared view produces an owned copy and preserves the source if allocation fails. ASCII tests work on substrings, and case-insensitive comparison accepts two loans of the same string. Non-ASCII bytes must match exactly. [Exclusive and copied edits](../../bench/utf8-ascii/mutate.vive) · [ASCII query and edit checks](../../bench/utf8-ascii/README.md)

## Convert UTF-16

[`utf16_unit_from_word(value)`](../utf16_unit.vive) accepts every
16-bit code unit, including surrogates.
[`utf8_scalar_from_word(value)`](../utf8_scalar.vive) accepts values
through U+10FFFF except U+D800 through U+DFFF. Both read `value` as a
shared word.

Pass a shared `Utf16Unit[]` to `utf8_string_from_utf16(units)` or
`utf8_string_from_utf16_lossy(units)`. You can keep using the slice
after either call.

The strict constructor reads shared 16-bit code units and refuses an unpaired surrogate. The lossy constructor emits U+FFFD for it and retains the following unit if it starts another character. Allocation refusal leaves the result vacant for either constructor. To encode, stream units from a UTF-8 view using a cloneable cursor tied to its backing string. The comparisons with Rust cover each Unicode scalar and each raw code unit. [Transcoding source](../utf16.vive) · [UTF-16 checks](../../bench/utf16/README.md)

## Read the Rust 1.88 inventory

For the deprecated Rust methods in the table, use `utf8_str_lines` for
`lines_any`, `utf8_str_trim_start` for `trim_left` and `utf8_str_trim_end`
for `trim_right`.

The pinned table identifies a checked operation or a stated subset for 81 of 117 Rust entries. Read the `note` column for the supported inputs, outputs and failure behavior. Use `vive_site` with its revision in `scope` to find the inspected definition. A row marked `no checked text entry` describes the public text API at the surveyed revision. Raw byte algorithms have a separate scope. [Text method inventory](rust-text-1.88.tsv) · [Collection and slice inventories](README.md)

| Rust API | Checked operation or subset | No checked text entry | Total |
| --- | ---: | ---: | ---: |
| `String` inherent methods | 29 | 8 | 37 |
| `str` methods via `String` dereference | 49 | 24 | 73 |
| `std::str` free functions | 1 | 4 | 5 |
| `Utf8Error` methods | 2 | 0 | 2 |
| Total | 81 | 36 | 117 |

The inventory comes from Rust 1.88 compiler metadata. Rustdoc inlined `std::string::String` and the contents of `std::str` into a local crate. The survey records call safety and excludes trait methods, functions on other string receivers and 16 nightly-only entries. [Rust 1.88 String](https://doc.rust-lang.org/1.88.0/std/string/struct.String.html) · [Rust 1.88 str](https://doc.rust-lang.org/1.88.0/std/primitive.str.html)

The owned-view and iterator reports used compiler `07792f6d`. Iterator timings include validation, owner construction, record emission and string destruction. The raw-view replay used Core binaries from `26c81bf25` and a driver checkout at `c7cb6a58`. Its timings include validation and all range queries. [Validation comparison](../../bench/utf8/README.md) · [Owned-string views](../../bench/utf8-view/README.md) · [Character and byte iteration](../../bench/utf8-iter/README.md) · [Raw-view measurements](../../bench/utf8-borrow/README.md)
