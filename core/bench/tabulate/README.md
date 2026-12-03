# Tabulated word procedures

A pure in-place word procedure can ask the native compiler to precompute the successful results for a finite input range. The compiler executes the checked body at each index and stores the results at the declared width.

```vive
private proc square in x:word ok = err =
  tabulate u16 256
  mul x x x
  return ok
end
```

For inputs 0 through 255 the native `square` uses a 256-entry read-only table. For larger inputs it runs the original procedure, including any refusal or fault. `u8`, `u16`, `u32` and `u64` select the table's physical storage. The compiler accepts 1 through 65,536 entries and reports the source procedure and row if evaluation refuses, faults, exceeds the per-row fuel budget or produces a value too wide for the table. It checks that every reachable helper uses only words, including generic helpers at their concrete type arguments. This excludes hidden allocation and mutation of external storage. The reference interpreter executes the original source.

When the values are already known, declare them directly:

```vive
private table steps u16
  7 8 9 10
  0x0100 0xffff
end
```

`call steps index else outside` replaces index `4` with `256`. An index of `6` or larger takes `outside` and leaves the index unchanged. Rows accept whitespace-separated decimal or hexadecimal words and `#` comments. Each value must fit the declared width; the same 1–65,536 entry limit applies. The native compiler emits a single read-only array and a bounds check. Omit `private` to make the table callable from another file.

## Check table generation

From `core/` with the [Core tools](../README.md) built and GCC with ASan/UBSan installed, run

```sh
python3 bench/tabulate/check.py
CC=gcc python3 bench/tabulate/native.py --sanitize
python3 bench/tabulate/literals.py
```

The [source checks](check.py) exercise admission and diagnostics. The [native checks](native.py) compare emitted tables with the corresponding procedures, and the [literal checks](literals.py) exercise direct row declarations. Each script exits 0 after its comparisons.

The separate [Lean initializer fixture](Reference.lean) includes a structurally hashed word. At `6110b259` its derived hash helper needs a `ref<word>` slot and the word-only tabulation check rejects it. Running `lake env lean --run bench/tabulate/Reference.lean` reproduces that diagnostic before its remaining assertions.
