# Xeon empty-pattern UTF-8 match

The registered `stdlib-utf8-matches-empty-unicode` input took 8.93% and 8.74% longer with the post-unification compiler on the Xeon Platinum 8573C. The two paired 95% intervals for post/pre were 1.058–1.121 and 1.071–1.118. The standing comparison requires a median difference of at least 5% and an interval excluding 1 in both seeds.

The operation enumerates every boundary where an empty pattern matches a 256-byte mixed UTF-8 string. The original driver independently checks the offset and length of each segment, every emitted byte and the untouched output suffix. The linked replay takes its inputs and expected output from that driver, reuses the same buffers for both arms and checks the complete frame after each timed batch. Its measured unit is a whole call, including construction, validation, traversal and disposal.

## Which change accounts for the time

The newer checked C removes redundant byte-read guards at labels `L17`, `L33` and `L5`. With Ubuntu Clang 18.1.3 and `-O3 -march=native`, the first displaced internal function, `vv_p_13`, begins at object offset 2,368 instead of 2,384. Its own body remains 175 bytes. Later internal function addresses move with it. The public entry remains at the same offset.

| Controlled post/pre comparison | Seed 20261102 | Seed 7112026 |
| --- | ---: | ---: |
| Ordinary native benchmark | 1.0893 | 1.0874 |
| Insert 16 bytes immediately before the first displaced post function | 0.9930 | 0.9952 |
| Move the corresponding pre function by 48 bytes to match post’s cache-line offset | 1.0097 | 1.0098 |
| Give all 15 functions common 64-byte-aligned slots | 0.9958 | 0.9854 |
| Give all 15 functions common 256-byte-aligned slots | 1.0027 | 1.0027 |
| Restore the three original guards in post | 0.9980 | 1.0002 |
| Remove the same three guards in pre | 0.9996 | 0.9874 |

Each intervention row is the median of 108 paired batches per seed, spread over three buffer offsets and three fresh processes per offset. The 16-byte treatment changes placement while keeping the post-unification source, bounds decisions and call behavior. Both common-slot treatments independently remove the slower direction. The measurements locate the effect in internal code placement. Hardware-counter attribution and a portable alignment policy remain open. [Xeon empty-pattern match layout investigation](https://github.com/vive-code-lang/vive/issues/259)

The original mapping experiment kept the stock pair slower in either load order and when remapping the two libraries to the same base and entry. Its 162 processes measured 3,888 batches, including separate identical-pre and identical-post controls. The six layout interventions measured another 2,592 batches in 108 processes. The numeric receipt retains each process ratio and an interval from resampling the nine independent processes per seed. It also includes the median over all paired batches shown above.

## Guest instructions and complete frames

The marked read-only visitor executed exactly 9,997 guest instructions in both frozen Vive versions. A whole call executed 27,171 before and 27,167 after. Clang++ and Rust executed 12,347 and 34,165 whole-call instructions on the same input. All four returned the same complete frame. These counts used an x86-64-v3 build supported by Callgrind. The clocks used host-native code.

For the 15 added reverse and terminator shapes, the two Vive visitors also have identical instruction totals. Each of the four current arms reproduces the complete output witness of the original packed-string study at `525e9b8c3`. The receipt includes these 60 fresh marked visits, the four-arm whole-call counts and the selected original rows. The wider C++ and Rust traversal comparisons are tracked separately. [UTF-8 search and delimiter traversal](https://github.com/vive-code-lang/vive/issues/135)

## Reproduce the placement experiment

From the repository root, use a Linux native check directory containing the four built arms of `std_primitive_utf8_search`. The quick command uses one seed and offset, six paired batches, a byte-identical pre control and the 16-byte intervention. The full command uses both original calibrations, every buffer placement, both load orders and all six interventions.

```sh
python3 benchmarks/results/2026-11-02-history/diagnostics/utf8_match_layout.py \
  --built /path/to/checked --cpu 82 --out /tmp/utf8-match-quick.json
python3 benchmarks/results/2026-11-02-history/diagnostics/utf8_match_layout.py \
  --built /path/to/checked --cpu 82 --full --out /tmp/utf8-match-full.json
```

The linked receiver took 1.558 seconds for the quick comparison and 28.044 seconds for the full 270-process confirmation on the qualification host. The quick stock, identical-pre and padded-post ratios were 1.0838, 1.0077 and 0.9946. The full pooled process medians were 1.0912, 1.0011 and 0.9979. [Paired native, placement and instruction evidence](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/text/split-policies/xeon-diagnosis.json.gz)
