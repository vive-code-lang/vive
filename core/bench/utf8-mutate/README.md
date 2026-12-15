<a id="checked-scalar-and-borrowed-string-append"></a>

# Checking UTF-8 edits and searches

This fixture covers owned string edits and searches over borrowed text. The [text library guide](../../std/coverage/TEXT.md) lists the callable operations, their byte boundaries and their results. The [conformance client](workload.vive) checks how an append or reserve affects the destination, its backing allocation and the surviving source view. To transfer the backing byte vector, use the [conversion fixture](../utf8-owned-bytes/README.md).

## Indexed edits and storage

Insertion and removal take a byte position at a scalar boundary. Range replacement validates both endpoints before editing the destination. An overlapping live loan prevents mutation. From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The first command below creates the histories consumed by the indexed replay. Each Lean replay uses the selected Core build and its SDK. Each check writes to a fresh child directory.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/utf8-mutate/check.py "$PWD" "$out/histories"
python3 bench/utf8-mutate/check_indexed_roundtrip.py "$PWD" "$out/histories" "$out/indexed"
python3 bench/utf8-mutate/check_capacity.py "$PWD" "$out/capacity"
python3 bench/utf8-mutate/check_replace.py "$PWD" "$out/replace"
python3 bench/utf8-mutate/check_replace_loan.py "$PWD" "$out/loans"
```

The [history replay](check.py) compares encoded bytes against Rust and observes the backing allocation on refusal. The [indexed replay](check_indexed_roundtrip.py) checks insertions and removals of every Unicode scalar. Add `--full-reference` to replay each saved history through the interpreter. [Capacity](check_capacity.py), [replacement](check_replace.py) and [loan rejection](check_replace_loan.py) run independently. Capacity and replacement save their samples and use the [compiled Reference reader](../../tests/integration/ReferenceCases.lean) to check results, bytes, allocation attempts and release of owners.

## Whitespace in a borrowed view

ASCII word and trim operations recognize space, tab, line feed, form feed
and carriage return. Unicode whitespace also includes vertical tab and
non-ASCII scalars. The [word mask](../../std/word_space.vive) compares
the low seven bits of each byte with 9 and 14. Neither addition can
carry into the next byte. The mask excludes high bytes, adds space
and removes vertical tab for ASCII.
Unicode trim and splitting include vertical tab and use the packed
scan only on words with no high bits set. They decode multibyte
scalars from the selected end. The scan returns both boundaries of
the first byte or scalar that changes class, so the next scan can
start after it. Each borrowed cursor stores only the unread interval.

[WordWindow.lean](WordWindow.lean) proves the masks for each lane of a
64-bit word with arbitrary neighbors. From `core/`, check the proofs with
`lake env lean bench/utf8-mutate/WordWindow.lean`.
The [ASCII](check_ascii_words.py) and [Unicode](check_unicode_space.py)
replays compare whole traversals on borrowed substrings with Rust.

Packed byte search tests the byte at the selected end first. It uses an
exact mask for a short window or a partial word, clearing the padded
lanes so a search for zero sees only the window. It tests whole groups
for a match by subtraction. That can mark extra lanes, so a second pass
locates the byte with an exact mask.
`window_group_empty` proves that a word has no marks exactly when it has
no matching byte. `window_equal_pair_lane` proves the adjacent-byte test
for each of the seven possible starts in one word. The
[packed window replay](check_word_window.py) compares both directions with
Rust on nested windows, including pairs that cross a word boundary.

The [literal matcher](../../std/utf8_search.vive) uses Two-Way search
for literals of at least three bytes. When 64 alignments fit, it marks
candidates by comparing three adjacent bytes near the critical split.
`window_triple_bit` proves that each bit of a packed mask byte represents
three equal octets at that lane. The matcher checks the rest of the
literal. The [search](check_search.py), [match](check_matches.py) and
[split](check_split_iter.py) replays compare complete results with Rust.

## Find a text study

The following studies track edits, search and traversal over several storage revisions. The original report preserves each compiler pin, input, counted interval and result. It includes experiments on the former packed-word representation. Use the linked clients to inspect the operation for each study.

| Fixture | Recorded comparison |
| --- | --- |
| <a id="borrowed-append-costs"></a>[Borrowed-range append](check.py) | [Borrowed append costs](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#borrowed-append-costs) |
| <a id="reserving-space-without-initializing-it"></a>[Capacity and allocation refusal](check_capacity.py) | [Reserving space without initializing it](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#reserving-space-without-initializing-it) |
| <a id="split-and-literal-edges"></a>[Splitting a string](check_split.py) | [Split and literal edges](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#split-and-literal-edges) |
| <a id="shared-word-equality"></a>[Byte equality](check_word_equal.py) | [Shared word equality](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#shared-word-equality) |
| <a id="literal-substring-search"></a>[Finding a literal](check_search.py) | [Literal substring search](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#literal-substring-search) |
| <a id="projected-byte-windows"></a>[Projecting a word window](check_word_window.py) | [Projected byte windows](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#projected-byte-windows) |
| <a id="adjacent-bytes-in-a-literal-search"></a>[Searching with adjacent bytes](check_search.py) | [Adjacent bytes in a literal search](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#adjacent-bytes-in-a-literal-search) |
| <a id="borrowed-literal-match-iterators"></a>[Stepping through matches](check_matches.py) | [Borrowed literal match iterators](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#borrowed-literal-match-iterators) |
| <a id="borrowed-literal-split-iterators"></a>[Splitting on a literal](check_split_iter.py) | [Borrowed literal split iterators](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#borrowed-literal-split-iterators) |
| <a id="short-literals-in-a-borrowed-cursor"></a>[Traversing short literals](check_split_iter.py) | [Short literals in a borrowed cursor](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#short-literals-in-a-borrowed-cursor) |
| <a id="ascii-words-and-trimming"></a>[ASCII whitespace](check_ascii_words.py) | [ASCII words and trimming](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#ascii-words-and-trimming) |
| <a id="borrowed-utf-8-lines"></a>[Lines and terminators](check_lines.py) | [Borrowed UTF-8 lines](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#borrowed-utf-8-lines) |
| <a id="unicode-whitespace-and-original-ranges"></a>[Unicode whitespace](check_unicode_space.py) | [Unicode whitespace and original ranges](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#unicode-whitespace-and-original-ranges) |
| <a id="dense-single-byte-splits"></a>[Splitting at repeated separators](check_split_iter.py) | [Dense single-byte splits](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-mutate/README.md#dense-single-byte-splits) |
