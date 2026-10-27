# Checked byte ranges

`byte_move data src dst count` moves bytes within a mutable view. The ranges can overlap. `byte_fill data first count value` fills a slice with a value from 0 through 255. Both check the full range before writing, including the start of an empty range. A refusal leaves every byte unchanged.

From `core/`, run `lake env lean --run bench/byte-ranges/Reference.lean` for the interpreter comparison. Run `python3 bench/byte-ranges/check.py` for the guarded native comparison. Use `--native-c PATH` to select a compiler and `--sanitize` to enable address and undefined-behavior sanitizers.
