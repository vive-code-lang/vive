# Core optimizer microbenchmarks

This directory supplies shared code to the native cases below. The C++ and Rust controls check the address range of each borrowed view and whether output storage overlaps input storage. The range-sum driver also uses the seeded byte generator. Each consumer's `case.toml` names the support files to copy into its build. [C++ view checks](view.hpp) · [Rust view checks](view.rs) · [Seeded generator](driver.hpp)

| Consumer | Work per timed call |
| --- | --- |
| [Checked byte addition](../checked_byte_lanes/case.toml) | Add two 8,192-byte rows. `full` writes the whole row, `middle` stops at a marker after 4,096 writes, and `first` refuses on the first overflowing sum. The driver checks the exact written prefix and untouched suffix. |
| [Byte range sum](../opt_byte_sum/case.toml) | Sum 128 bytes of a 136-byte view, cycling through eight starting offsets. The driver checks each sum and requires that an out-of-range end leaves the result slot untouched. |
| [Pixel layout](../pixel_format/README.md) | Decode one tag into two disjoint word outputs. The driver checks the channel count and byte stride, including reserved tags. |
| [Reflected IEEE CRC32](../../../stdlib/bytes/std_crc32/case.toml) | Continue a checksum over 63, 1,472 or 65,536 bytes. Each length has portable and native variants. |

List the exact selectors and units from the repository root. For the middle-marker case the unit is one attempted row, which includes the early exit.

```sh
./benchmarks/bench list 'opt-checked-byte-add-*' opt-byte-range-sum 'opt-pixel-layout-*' 'crc32-*'
./benchmarks/bench check opt-checked-byte-add-middle
```

See the [suite guide](../../../../README.md) for timings and the [optimizer studies](../../../../studies/core/optimizer/README.md) for compiler and instruction measurements. The [frozen optimizer catalog](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/core/optimizer/opt_support/README.md) describes the earlier weave, split and digest experiments at their original revision.
