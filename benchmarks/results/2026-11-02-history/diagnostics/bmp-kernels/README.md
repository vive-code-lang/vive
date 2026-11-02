# Checked BMP palette words and padded rows

The original 127×64 PAL8 frame invokes a 256-word palette map and a padded-row copy. The native cases preserve the full palette and eight 641-pixel BGR24 rows. Both compiler versions, Clang++ and Rust pass the same output and refusal checks. [Registered products](../../../../studies/ffmpeg/reservation_products/images/bmp/README.md) · [Two seeds on M5 and Xeon](../../evidence/ffmpeg/bmp-native.json.gz)

| Kernel | Two M5 seeds | Two Xeon seeds | Xeon controlled intervention |
| --- | --- | --- | --- |
| 256 PAL8 words | Post / Clang++ 1.962×, 2.039× | Post / Clang++ 2.114×, 2.301× | Post / Clang++ 2.542–2.566× at four entry alignments. One unaligned 32-bit load and store per word brings it to 0.948–0.953×. |
| Eight padded BGR24 rows | Post / pre 0.884×, 0.843× | Post / pre 1.106×, 1.129× | Post / pre 1.144–1.156×. Restoring the pre-unification guarded disjoint copy brings it to 0.997–1.001×. |

The checked palette map assembles each 32-bit input from four byte loads and emits four byte stores. LLVM vectorizes both compilers' units. The M5 unit uses interleaved `ld4` and `st4` instructions. The Xeon unit uses byte permutations and unpacking. The Clang++ control loads words, masks the high byte and stores words. Replacing just the loads or just the stores leaves the post unit at 2.68–2.78× Clang++. Replacing both eliminates the gap while preserving the original endian conversion, mask, length checks and packet boundaries. This cost is present on both sides of unification.

The BGR24 worker copies 1,923 active bytes from each 1,952-byte input row into a 1,924-byte wire row and clears its padding byte. The old lowering recognizes a proved byte identity map and emits `vv_copy_disjoint`. The unified lowering emits the scalar fallback after folding its shift-by-zero and XOR-by-zero operations. Adding back just the guarded copy recovers the pre-unification time on the Xeon across all four alignments. The M5 runs favored the post unit. [Existing bulk-map issue](https://github.com/vive-code-lang/vive/issues/87) · [Other affected FFmpeg clients](../ffmpeg-folded-copy/README.md)

```sh
./benchmarks/bench check 'bmp-*' --before /path/to/pre-unification --after /path/to/post-unification --out /tmp/vive-bmp-native
python3 benchmarks/results/2026-11-02-history/diagnostics/bmp-kernels/replay.py \
    --built /tmp/vive-bmp-native --output /tmp/vive-bmp-diagnosis --cpu 8
```

The Linux diagnostic runs the original case workloads in forked children with identical input placements. Each executable entry starts at offset 0, 16, 32 or 48 modulo 64. It rotates the source, intervention, Clang++ and Rust arms across 24 blocks and two seeds, checking the complete output and refusal cases before every clock. All paired workload checksums matched in 1,152 samples. `--smoke` checks every arm and alignment with 32 calls. [Paired samples](samples.tsv.gz) · [Per-alignment results](summary.json)
