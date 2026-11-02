# Checked BMP palette words and padded rows

The original 127×64 PAL8 frame invokes a 256-word palette map and a padded-row copy. The native cases preserve the full palette and eight 641-pixel BGR24 rows. Both Vive compilers, Clang++ and Rust pass the same output and refusal checks. The table uses the word-access Rust control for the palette and the original four-arm series for padded rows. [Registered products](../../../../studies/ffmpeg/reservation_products/images/bmp/README.md) · [Palette word-control measurements](../../evidence/ffmpeg/bmp-rust-word.json.gz) · [Original palette and row measurements](../../evidence/ffmpeg/bmp-native.json.gz)

| Kernel | Two M5 seeds | Two Xeon seeds | Xeon controlled intervention |
| --- | --- | --- | --- |
| 256 PAL8 words | Post / Clang++ 1.997×, 1.999×. Post / Rust 2.017×, 2.063×. | Post / Clang++ 2.379×, 2.369×. Post / Rust 2.153×, 2.309×. | Post / Clang++ 2.542–2.566× at four entry alignments. One unaligned 32-bit load and store per word brings it to 0.948–0.953×. |
| Eight padded BGR24 rows | Post / pre 0.884×, 0.843× | Post / pre 1.106×, 1.129× | Post / pre 1.144–1.156×. Restoring the pre-unification guarded disjoint copy brings it to 0.997–1.001×. |

The first Rust control iterated over four-byte slices. Its post / Rust ratios were 0.696× and 0.877× on M5 and 0.690× in both Xeon seeds. The current Rust control uses `read_unaligned` and `write_unaligned` on 32-bit words, with the same mask, endian conversion and buffer limits. Rust / Clang++ was 1.006× and 1.003× on M5 with Rust 1.96.0, and 1.102× and 1.026× on Xeon with Rust 1.88.0. Both Xeon seeds used CPU 84 with zero busy ticks on sibling 85. [Rust source at the measured revision](https://github.com/vive-code-lang/vive/blob/d389772cf4a894e2ef59a8556700d20063fb485a/benchmarks/cases/ports/ffmpeg/video/video_bmp_palette/baseline.rs)

A separate Xeon comparison held the entry addresses and input buffers fixed and compiled both Rust controls with Rust 1.97.1. Across four offsets, the byte-slice Rust control took 3.92–3.99× Clang++'s time. The word control took 0.921–0.928× in the first run and 0.940–0.945× in the repeat. The checked word-load/store intervention took 0.949–0.955× Clang++ in that repeat. [Individual observations from the repeat](rust-word-samples.tsv.gz) · [Per-offset comparisons](../../evidence/ffmpeg/bmp-rust-word.json.gz)

The checked palette map assembles each 32-bit input from four byte loads and emits four byte stores. LLVM vectorizes both compilers' units. The M5 unit uses interleaved `ld4` and `st4` instructions. The Xeon unit uses byte permutations and unpacking. The Clang++ control loads words, masks the high byte and stores words. Replacing just the loads or just the stores leaves the post unit at 2.68–2.78× Clang++. Replacing both eliminates the gap while preserving the original endian conversion, mask, length checks and packet boundaries. This cost is present on both sides of unification. The frontend retains element width and byte order in its map specification. The checked identity-map planner recognizes a byte copy and a word swap. This mapper clears the high byte of each word. [Checked word map issue](https://github.com/vive-code-lang/vive/issues/227) · [Registered encoder intervention](registered.md)

The BGR24 worker copies 1,923 active bytes from each 1,952-byte input row into a 1,924-byte wire row and clears its padding byte. The old lowering recognizes a proved byte identity map and emits `vv_copy_disjoint`. The unified lowering emits the scalar fallback after folding its shift-by-zero and XOR-by-zero operations. Adding back just the guarded copy recovers the pre-unification time on the Xeon across all four alignments. The M5 runs favored the post unit. [Existing bulk-map issue](https://github.com/vive-code-lang/vive/issues/87) · [Other affected FFmpeg clients](../ffmpeg-folded-copy/README.md)

```sh
./benchmarks/bench check 'bmp-*' --before /path/to/pre-unification --after /path/to/post-unification --out /tmp/vive-bmp-native
python3 benchmarks/results/2026-11-02-history/diagnostics/bmp-kernels/replay.py \
    --built /tmp/vive-bmp-native --output /tmp/vive-bmp-diagnosis --cpu 8
```

The Linux diagnostic runs the original case workloads in forked children with identical input placements. Each executable entry starts at offset 0, 16, 32 or 48 modulo 64. It rotates the source, intervention, Clang++ and Rust arms across 24 blocks and two seeds, checking the complete output and refusal cases before every clock. All paired workload checksums matched in 1,152 samples. `--smoke` checks every arm and alignment with 32 calls. [Paired samples](samples.tsv.gz) · [Per-alignment results](summary.json)
