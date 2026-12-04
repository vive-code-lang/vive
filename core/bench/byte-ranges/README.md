# Checked byte ranges

`byte_move data src dst count` moves bytes within a mutable view. The ranges can overlap. `byte_fill data first count value` fills a slice with a value from 0 through 255. Both check the full range before writing, including the start of an empty range. A refusal leaves every byte unchanged.

`byte_equal left right` succeeds when both ranges have the same length and contents, including two empty ranges. It borrows the bytes without allocating. Use [`if try invoke byte_equal(src[first,count], src[0,prefix])`](ranges.vive) to skip the branch when either window is out of bounds or the bytes differ. Use `byte_equal(left, right)?` to propagate a mismatch.

From `core/`, run `lake env lean --run bench/byte-ranges/Reference.lean` for the interpreter comparison. Run `python3 bench/byte-ranges/check.py` for the guarded native comparison. Use `--native-c PATH` to select a compiler and `--sanitize` to enable address and undefined-behavior sanitizers.

The native compiler can lower an ordinary directional byte loop to a bulk move after it checks both ranges and the direction. A loop that reads its earlier writes or fails partway through still follows its sequential instructions. From `core/`, run `python3 bench/byte-ranges/check.py --scans` for the protected-page comparison and `lake env lean --run bench/byte-ranges/ScanReference.lean` for the interpreter. The native scans compare the full writable page and the returned scalar, which combines the live words. They also exercise split mutable windows and an unchecked wrapper whose source and destination overlap.
