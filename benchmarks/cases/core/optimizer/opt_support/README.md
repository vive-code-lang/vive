# Core optimizer microbenchmarks

This directory supplies shared code to the native cases below. The C++ and Rust controls check the address range of each borrowed view and whether output storage overlaps input storage. The range-sum driver also uses the seeded byte generator. Each consumer's `case.toml` names the support files to copy into its build. [C++ view checks](view.hpp) · [Rust view checks](view.rs) · [Seeded generator](driver.hpp)

| Consumer | Work per timed call |
| --- | --- |
| [Checked byte addition](../checked_byte_lanes/case.toml) | Add two 8,192-byte rows. `full` writes the whole row, `middle` stops at a marker after 4,096 writes, and `first` refuses on the first overflowing sum. The driver checks the exact written prefix and untouched suffix. |
| [Strided sums](#strided-sums) | Add two padded byte planes into 16-bit cells and advance an output cursor after each complete row. |
| [Byte range sum](../opt_byte_sum/case.toml) | Sum 128 bytes of a 136-byte view, cycling through eight starting offsets. The driver checks each sum and requires that an out-of-range end leaves the result slot untouched. |
| [Pixel layout](../pixel_format/README.md) | Decode one tag into two disjoint word outputs. The driver checks the channel count and byte stride, including reserved tags. |
| [Reflected IEEE CRC32](../../../stdlib/bytes/std_crc32/case.toml) | Continue a checksum over 63, 1,472 or 65,536 bytes. Each length has portable and native variants. |

List the exact selectors and units from the repository root. For the middle-marker case the unit is one attempted row, which includes the early exit.

```sh
./benchmarks/bench list 'opt-checked-byte-add-*' opt-byte-range-sum 'opt-pixel-layout-*' 'crc32-*'
./benchmarks/bench check opt-checked-byte-add-middle
```

See the [suite guide](../../../../README.md) for timings and the [optimizer studies](../../../../studies/core/optimizer/README.md) for compiler and instruction measurements. The [frozen optimizer catalog](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/core/optimizer/opt_support/README.md) describes the earlier weave, split and digest experiments at their original revision.

## Strided sums

Does the native compiler still vectorize the inner loop when the caller
supplies row strides and a writable cursor? The [strided variant](../checked_byte_lanes/strided_sum/rows.vive)
adds two byte planes into little-endian 16-bit cells. Its
[optional shapes](../checked_byte_lanes/strided_sum/case.toml) use 13 padded
rows of 7 or 521 cells. A 10% slowdown on long rows warrants checking the
loop. The short shape helps distinguish the cost of entering the function
and opening each row.

The [driver](../checked_byte_lanes/strided_sum/workload.cpp) varies the bytes
and buffer alignment by seed. It compares all output, padding and cursor
progress with an independent sum. Overlapping cursors must refuse without
writing. A destination one byte short retains all completed rows and leaves
the cursor at the start of the final row. Each timed call resets the cursor,
fills all 13 rows and contributes to the checksum.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'opt-strided-sum-*' --out "$dir/build"
./benchmarks/bench run 'opt-strided-sum-*' --built "$dir/build" --out "$dir/timing"
```

On Linux, use GCC to build the same kernel for the host CPU and print
vectorization decisions. Add this library to the timed run to compare it
with the usual Clang and Rust builds.

```sh
p="$dir/build/prepared"
gcc -std=c11 -O3 -march=native -shared -fPIC -fopt-info-vec-optimized \
    -I "$p/runtime/after" "$p/kernels/strided_sum/after.c" -o "$dir/gcc.so"
./benchmarks/bench run 'opt-strided-sum-*' --built "$dir/build" \
    --variant gcc "$dir/gcc.so" --out "$dir/paired"
```
