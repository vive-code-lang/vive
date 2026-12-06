# Checked byte ranges

`byte_move data src dst count` moves bytes within a mutable view. The ranges can overlap. `byte_fill data first count value` fills a slice with a value from 0 through 255. Both check the full range before writing, including the start of an empty range. A refusal leaves every byte unchanged.

Use `same = left == right` to compare byte ranges. Both ranges stay
borrowed and two empty ranges compare equal. `guard left == right`
refuses on a length or content mismatch.
Use [`if try invoke byte_require_equal(src[first,count], src[0,prefix])`](ranges.vive)
to handle a mismatch or invalid window locally.

`byte_is_periodic(src, period)?` tests whether the bytes repeat every `period` positions.
The last block may be partial, so `"abcabcab"` has period 3. A period at least
as long as the span matches, and period zero refuses. `byte_is_filled(src, value)?`
tests whether every byte equals `value` and accepts the same values from 0
through 255 as `byte_fill`. Both predicates match empty spans for valid arguments.

From `core/`, run `lake env lean --run bench/byte-ranges/Reference.lean` for the interpreter comparison. Run `python3 bench/byte-ranges/check.py` for the guarded native comparison. Use `--native-c PATH` to select a compiler and `--sanitize` to enable address and undefined-behavior sanitizers.

The native compiler can lower an ordinary directional byte loop to a bulk move after it checks both ranges and the direction. A loop that reads its earlier writes or fails partway through still follows its sequential instructions. From `core/`, run `python3 bench/byte-ranges/check.py --scans` for the protected-page comparison and `lake env lean --run bench/byte-ranges/ScanReference.lean` for the interpreter. The native scans compare the full writable page and the returned scalar, which combines the live words. They also exercise split mutable windows and an unchecked wrapper whose source and destination overlap.
