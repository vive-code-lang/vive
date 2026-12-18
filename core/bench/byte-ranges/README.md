# Checked byte ranges

Use [`byte_copy_range`](../../std/primitives.md#copy-a-byte-window) to
copy between disjoint views. Use `byte_move data src dst count` to
move bytes within one view, including overlapping ranges.
`byte_fill data first count value` fills a slice with a value from 0
through 255. All three check the complete windows before writing.
An empty window can start at the end of the view. Refusal preserves
every byte.

Use `same = left == right` to compare byte ranges. Both ranges stay
borrowed and two empty ranges compare equal. `guard left == right`
refuses on a length or content mismatch.
Use [`if try invoke byte_require_equal(src[first,count], src[0,prefix])`](ranges.vive)
to handle a mismatch or invalid window locally.

`byte_is_periodic(src, period)` tests whether the bytes repeat every `period` positions.
The last block may be partial, so `"abcabcab"` has period 3. A period at least
as long as the span matches, and period zero refuses. `byte_is_filled(src, value)`
tests whether every byte equals `value` and accepts the same values from 0
through 255 as `byte_fill`. Both functions return `bool` and match empty spans
for valid arguments. Use them directly in a condition or convert the result
with `word` when a caller needs a numeric flag.

From `core/`, run `lake env lean --run bench/byte-ranges/Reference.lean` for the interpreter comparison. Run `python3 bench/byte-ranges/check.py` for the guarded native comparison. Use `--native-c PATH` to select a compiler and `--sanitize` to enable address and undefined-behavior sanitizers.

The native compiler can transfer the prefix that fits both views and both
loop limits. When a forward copy writes into the source at a higher
address, the bytes between the two starting addresses repeat. A short
view leaves the original failing instruction to report the cursor and
retain any completed writes.

From `core/`, run `python3 bench/byte-ranges/check.py --scans` for the protected-page comparison and `lake env lean --run bench/byte-ranges/ScanReference.lean` for the interpreter. The native scans compare the full writable page and the returned scalar, which combines the live words. They also exercise split mutable windows and an unchecked wrapper whose source and destination overlap.
