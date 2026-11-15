# Transfer word ranges across separate buffers or sibling views

From the repository root, run `./benchmarks/bench check std-slice-ranges-word-overlap-right` to check this workload or `./benchmarks/bench run std-slice-ranges-word-overlap-right` to time it. Maintained shapes: `std-slice-ranges-word-overlap-right`. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

The same historical Core template and C++ control swap equal spans, reject overlaps for swaps and copy overlapping words in either direction. Rust uses swap_with_slice or copy_within. Only the transfer is timed. A full ordered digest observes both buffers, including untouched prefixes and suffixes.

[Original workload and evidence](../../../../../core/bench/slice-range-transforms/README.md)
