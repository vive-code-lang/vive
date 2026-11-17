# VVC intra reference construction

`--enable-libvive-vvc-intra-edges` replaces FFmpeg 8.1.1's
`prepare_intra_edge_params` in the 8-, 10-, and 12-bit decoder. Surface derives
the reference lengths and filters, reads reconstructed neighbors in coding
order, substitutes missing samples, and extends the selected edges for angular
prediction. The adapter borrows the decoder's frame and scratch arrays, calls
its reference filter when requested, and returns the selected pointers.

Run `python3 check.py STOCK_BUILD CHECKED_BUILD PROVIDER_ARCHIVE_DIR` for the
direct comparison. It compares all four scratch arrays, both pointer offsets
and the interpolation flag with FFmpeg's own worker and availability helpers.
The cases include missing, partial and available neighbors, intra subpartitions,
multiple reference lines, wide angles, both stride signs and all three depths.

The macOS arm64 and Linux x86-64 builds enabled this provider alongside VVC
intra modes, pixels, prediction dispatch and CCLM. Linux compiled the portable
Surface-generated C with Clang. On each host, 112,860 preparations and 19,296
whole prediction planes matched. Stock and checked passed all 32 native VVC
FATE targets. All 2,344,017,408 bytes of decoded raw video matched on each host.
