# Tabulated procedures

A pure in-place word procedure can ask the native compiler to precompute the successful results for a finite input range. The compiler executes the checked body at each index and stores the results at the declared width.

```vive
proc square in x:word ok = err =
  tabulate u16 256
  mul x x x
  return ok
end
```

For inputs 0 through 255 the native `square` reads a constant array. For larger inputs it runs the original procedure, including any refusal or fault. `u8`, `u16`, `u32` and `u64` select the table's physical storage.

For a procedure that returns a fresh value, omit the width. The compiler uses the result type, including nested records and arrays. See [the indexed point example](../../design/packages.md#tabulate-an-indexed-value).

The compiler accepts 1 through 65,536 entries. It reports the source procedure and row if evaluation refuses, faults, exceeds the per-row fuel budget or produces a value too wide for the table. Each reachable helper can work with integral values and borrow them locally. No table input or result can reference external storage. The interpreter always runs the original procedure.

When the values are already known, indent the rows under the table header.

```vive
table steps u16
  7 8 9 10
  0x0100 0xffff
```

`call steps index else outside` replaces index `4` with `256`. An index of `6` or larger takes `outside` and leaves the index unchanged. Rows accept whitespace-separated decimal or hexadecimal words and `#` comments. Each value must fit the declared width; the same 1–65,536 entry limit applies. The native compiler emits a single read-only array and a bounds check. Omit `private` to make the table callable from another file.

## Check table generation

From `core/` with the [Core tools](../README.md) built and GCC with ASan/UBSan installed, run

```sh
python3 bench/tabulate/check.py
CC=gcc python3 bench/tabulate/native.py --sanitize
python3 bench/tabulate/literals.py
lake env lean --run bench/tabulate/Reference.lean
```

The [source checks](check.py) exercise admission and diagnostics. The [native checks](native.py) compare emitted tables with the corresponding procedures, and the [literal checks](literals.py) exercise direct row declarations. In [the native fixture](native.vive), `medium` adds 500 both inside and outside its table, even when optimization removes the copy and guard.

The [Lean initializer fixture](Reference.lean) checks a helper that compares a word with itself, a derived hash that borrows its input, shared evaluation and the first failing row for each kind of error.
