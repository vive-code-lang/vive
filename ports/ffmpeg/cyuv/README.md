# Creative YUV and Auravision v1

Enable the CYUV provider to decode Creative YUV (`cyuv`) and Auravision v1 (`aura`) through FFmpeg's registered decoder. It reads the prediction tables, reconstructs planar YUV 4:1:1 rows and copies bottom-up UYVY rows. FFmpeg owns the registered codecs, AVPacket references and frame allocation. The provider checks active plane spans before writing, including signed strides, shared backing buffers and packet padding. Auravision v2 uses a separate decoder.

Build stock and checked FFmpeg and FFprobe from the same n8.1.1 source. Set `ARCHIVE` to the FFmpeg source archive and `SAMPLES` to the FATE sample directory that contains `cyuv/cyuv.avi` and `auravision/SOUVIDEO.AVI`.

```sh
python3 ports/ffmpeg/cyuv/build.py stock --archive "$ARCHIVE" --out "$OUT" --cc clang -j 1
python3 ports/ffmpeg/cyuv/build.py vive --archive "$ARCHIVE" --out "$OUT" --cc clang -j 1
python3 ports/ffmpeg/cyuv/check.py --build "$OUT" --samples "$SAMPLES" --out "$OUT/observed"
```

The checked build links the five functions from a static library. Add `--local-exports` to the `vive` build and the corresponding `check.py` command to compile them into the original decoder translation unit. `--native` accepts a separately built Core compiler. The ordinary combined media build discovers `upstream/packages/cyuv.py`, which enables both decoders and the AVI input needed by the two films.

The reader runs the upstream `fate-cyuv` and `fate-auravision-v1` targets, reconstructs the pixels from the demuxed packet bytes, and compares full-file and stdin output with and without `-xerror`. Creative YUV produces 150 frames. The Auravision file produces 24 frames and ends with a 13,984-byte packet where the decoder expects 14,448 bytes. The reader checks both the ordinary output and the fatal exit on that packet.

The frame client retains decoded AVFrames through decoder teardown and exercises alternate allocation layouts, read-only buffers, allocation failures and guarded packet views. On Linux the original decoder faults on the deliberately overdeclared protected packet. The checked decoder returns `AVERROR_INVALIDDATA` before touching it. Each generated `resident` client also decodes the actual packets eight times and compares every frame to the independent pixels. Passing `clock` instead of `proof` times the registered packet send/receive calls.

```sh
"$OUT/observed/vive/resident" "$SAMPLES/cyuv/cyuv.avi" \
    "$OUT/observed/vive/films/cyuv-file/decode.stdout" 8 clock
```

`timing-plan.json` fixes the four-program comparison. On Linux, after qualifying a physical CPU and its SMT sibling, run `bench.py` pinned to the worker. Supply each original build and its `check.py` output with `--official`, `--git`, `--official-observed` and `--git-observed`. The sampler accepts `--samples`, `--worker`, `--sibling` and `--out` and records the raw child observations and paired medians.

## Timings

The public c6 compiler and Clang 18 built the original programs for both source distributions. Each ratio is the median paired Vive/stock time across 24 orders. The resident column measures the registered decoder calls for eight passes over the complete film. Whole-file and stdin columns measure the entire FFmpeg process and include its raw pixel output.

| Film and build | Resident | Whole file | Stdin |
| --- | ---: | ---: | ---: |
| Creative YUV, external | 1.498× | 1.054× | 1.054× |
| Creative YUV, embedded | 1.507× | 1.066× | 1.059× |
| Auravision, external | 1.480× | 1.036× | 1.036× |
| Auravision, embedded | 1.496× | 1.040× | 1.033× |

The study accepted 144 of 161 measured groups and recorded 2,576 original child processes. The per-cell times, paired ranges, exclusions and ELF build IDs are in `timing-results.json`. `qualification.json` contains the functional observations and the earlier comparison of stock, scalar and packed decoders under compiler 918b011b.
