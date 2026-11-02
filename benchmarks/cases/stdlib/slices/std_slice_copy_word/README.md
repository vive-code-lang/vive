# Bit-preserving word copy from a checked slice

The checked library and the original Clang and Rust controls copy a contiguous range from a second buffer, with the same integer bit patterns used in the original float and word study. Only the copy worker is timed. Setup, byte serialization and the ordered digest are outside the clock. Every run checks the entire destination and source image.

[Original workload and evidence](../../../../../core/bench/slice-range-transforms/README.md)
