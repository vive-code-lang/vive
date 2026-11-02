# FITS registered decode and typed pixel rows

The R56 jobs generate the original 31×17 and 320×180 integer, four-plane and floating-point images. Their public AVCodec clients exercise encode, decode and both input strides. Their file and stdin jobs run the complete FFmpeg program. The generator reproduces all ten original raster and FITS files byte for byte.

The R57 jobs decode the original 512×512 Hubble FATE primary HDU. The direct row, warmed registered decoder and whole command have distinct clocks. The typed scalar C baseline uses the original strict flags. The registered C substitution replaces only the signed-16 checked row and forwards other formats. Five row variants retain the historical general, fixed-tag, four-way and specialized choices. The 719-instruction four-way x86-64 unit was rebuilt from the retained disassembly because the original candidate source and object were absent. The original two marked images reproduced its 7,946,240 guest instructions and 802,816 conditional branches. Its modeled conditional misses differed by five.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build fits-signed16 \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 24
./benchmarks/bench study ffmpeg-port-fits-signed16 -- --cache "$CACHE" --job row-instructions-and-branches --cpu 79
python3 -I benchmarks/studies/ffmpeg/reservation_products/image_rows/fits-signed16/check_rounding.py \
  --cache "$CACHE" --out rounding.json
```

Preparation downloads the [original FFmpeg FATE sample](https://fate-suite.ffmpeg.org/fits/x0cj010ct_d0h.fit) unless `--input x0cj=/path/to/x0cj010ct_d0h.fit` is supplied. The retained image begins at byte 11,520. All 524,288 output bytes are checked. The fixed-tag control selects little-endian output, while the scalar, general and specialized rows also accept big-endian output. Native rounding and sticky flags are checked outside Valgrind.

On a Xeon Platinum 8573C, the specialized row took 1.35–1.36× the strict scalar C time. Across two literal images it executed 8,985,600 instructions and 1,588,224 conditional branches, versus 6,843,392 and 528,384 for the scalar. Substituting the scalar in the registered program reduced the warmed call from 1.065–1.067× stock to 0.837–0.850×. Whole file and stdin runs were within 3.2% of stock. The complete 62-job two- and nine-round replays took 9.72 and 38.42 seconds. See [the measurements](results/xeon-8573c.json) and [the paired observations](results/paired.jsonl.gz).

With the original FFmpeg source distributions and media present, rebuilding nativeC and the checked products took 259.95 seconds. A one-round run of all 62 jobs verified 144 complete arm outputs. See [the source-build receipt](results/source-replay.json).

The signed row and the four-plane floating-point decoder have separate follow-ups. [Signed-16 row performance #194](https://github.com/vive-code-lang/vive/issues/194) and [registered float decoder performance #195](https://github.com/vive-code-lang/vive/issues/195).

The R56 source is `e0267cd94b4ff0553fbee5aff05005932b7e63b1`, the signed-row source is `724e0e00a5fa33a69cf29556cbc30a273c65bba1`, and the Core issuer is `29176212064cd86d664c2aeecfbbbe8a110623db`. Preparation stages those high-level inputs, builds their Core compiler and runs the original FITS exporters. The FFmpeg adapter and patch context retain upstream terms. See [the FFmpeg licenses](../../../../../../ports/ffmpeg/upstream/licenses) and [project licensing](../../../../../../docs/licensing.md).

The prepared default and full scopes, output checks and command times are listed in the [registered image measurements](../../images/DEFAULTS.md).
