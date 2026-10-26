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

Run from `core/` with `vive` and `nativeC` built:

```sh
python3 bench/tabulate/check.py
lake env lean --run bench/tabulate/Reference.lean
python3 bench/tabulate/native.py --sanitize
python3 bench/tabulate/literals.py
```
