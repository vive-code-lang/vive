# Conversion guard qualification

[The test program](program.vive) widens a `Small` value (0–255) to
`Wide` (0–65,535). Every valid `Small` fits in `Wide`, so the conversion
can skip a second range check. In `Wide(x + 1)`, the addition still uses
the domain of `x`. When `x` is 255, the addition traps before conversion.
This case catches an optimization that widens the addition prematurely.

For source domain `[a,b]` and destination domain `[c,d]`, the check is
redundant when `c <= a` and `b <= d` **and** evaluation has already
established membership in the source domain. Count entry checks, provider
result checks, intermediate arithmetic and narrowing conversions when
reviewing that assumption. Keep evaluation order, copies and nominal types
intact. The [literal cases](cases.json) include reassignment and nested
conversions, where a value can change after a previous check.

## Check the overflow boundary

From the repository root, build the tools with the [pinned toolchain](../../../core/README.md#try-it).
With input 254, the addition reaches the upper bound of `Small`. The
command returns value 255 and exits successfully.

```sh
./dev build
./surface/vive run surface/tests/conversions/program.vive --entry intermediate --inputs '[254]'
```

Increasing the input to 255 makes the addition overflow. Expect
`{"status":"trap"}` and exit status 1.

```sh
./surface/vive run surface/tests/conversions/program.vive --entry intermediate --inputs '[255]'
```

## Replay the scalar cases

The native replay also requires `clang-18`, its ASan/UBSan runtimes and GNU `size`. The [runner](check.py)
checks for a clean Core and fixture directory and requires a build revision
matching `HEAD`. Build and replay at the same commit.

```sh
./dev build
run_dir=$(mktemp -d)
python3 surface/tests/conversions/check.py \
  --artifacts "$run_dir/scalar" --core-tools-built-from HEAD
```

The runner uses 29 literals frozen at `e1bb6ae1`. Each goes through inline
and shared calls, Core admission, reference evaluation and native execution
at `-O0`, `-O2` and with fatal sanitizer errors. A trapping call must
preserve the caller's output sentinel. Inspect `$run_dir/scalar/report.json`
for the status, 58 reference and 174 native observations, and sizes per
export. Command durations include process startup.

For changes affecting provider words, also run the [failure-scope
matrix](../resources/failure-scope/README.md) with `--normal` for each
`--source-suite` (`original` and `admission-neighbors`). These cases cover
provider refusal, malformed outputs, owner consumption and finalization on
a modeled trap.

## Recorded scalar result

The unoptimized-guard source at `29b461a9` and containment source at `11389f23`
each pass 58 Reference and 174 native observations. The retained [before](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/before.json)
and [after](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/after.json) records
cover nine functions through each of the two emitters:

| Sum across 18 exports | Before | After |
| --- | ---: | ---: |
| Emitted Core bytes | 8,616 | 8,254 |
| Generated C bytes | 17,956 | 17,114 |
| O0 fixture `.text` bytes | 16,106 | 15,658 |
| O2 fixture `.text` bytes | 6,520 | 6,520 |

Core output falls 4.2% and C output 4.7%. O2 native text and the ordinary O0/O2
ELF file lengths do not improve. These sums compare the same independent exports;
they are not the size of one linked program. Sanitizer instrumentation/debug
metadata is not a product footprint. No compile-time or runtime-speed improvement
is established by the per-command elapsed times.

Both unchanged resource matrices also pass at `11389f23`: 945 native/315
Reference observations for the original forms and 651/217 for the neighbors.
The [resource receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/resources.json)
and [neighbor receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/neighbors.json)
retain malformed provider values, error precedence and actual cleanup events.
For the inline/shared main resource clients, generated C shrinks by 168 bytes
per entry. O2 text remains 4,553 bytes for replace and 4,569 for keep, still
160 bytes above their corresponding manual controls. The pilot does not close
that difference or establish a full deployment win.
