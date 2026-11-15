# Packed MPEG-4 B-frames

Select `mpeg4_unpack_bframes` to unpack DivX-style packed MPEG-4 B-frames. Vive reads the start codes, removes the DivX packed marker, and decides when to split, replace, exchange, retain or drop a saved B-frame. An owned `SavedVop` holds the retained FFmpeg buffer reference. FFmpeg supplies the public packet API, allocation, writable-buffer conversion, logging and reference counters. The MPEG-4 decoder and AVI muxer are the original native implementations.

The initial implementation is `b7a0d5cd`. Source `8ff4a43a` uses the standard-library `byte_find` from `74f14266` to find the next possible start code. The Vive scanner checks both zero prefix bytes and the following code. The byte search handles eight bytes at a time in a borrowed view and reads the final partial word byte by byte. The compiler used for both revisions is `7337ecfd`. Its status-only ABI lets the checked marker edit return success without an artificial output word.

## Behavior

The three selected builds of `b7a0d5cd` and `8ff4a43a` all called the checked archive. The two that requested caller-local exports generated the checked header but still imported the four Vive functions from that archive. Both pristine controls and the three selected products passed the original `fate-mpeg4-bsf-unpack-bframes` and `fate-mpeg4-packed` tests. At `6ef41fbc`, the Clang 18 and GCC 13 ASan/UBSan registered objects contain all four roots. Both corrected programs passed the same public packet cases, whole-file comparisons, four source interventions, ownership refusal and two upstream tests. [Physical linkage and repeated results](caller-local-linux.json)

- The public BSF comparison covers 56 contexts per pair. It reads all 121 output packets after filter teardown, verifies 124 input buffer and opaque-reference releases, and injects three real allocation refusals. The cases distinguish 18-, 19- and 20-byte N-VOP packets, writable and read-only inputs, marker positions on both sides of the 255-byte boundary, flush, buffer replacement and overlapping VOP ownership. All 114,412 output bytes and packet properties match stock.
- Nine original recordings were fed as files and pipes. All 18 comparisons matched stock, including 1,404 output packets, 11,046,962 AVI bytes and 444,159,360 decoded pixel bytes. Native demuxing of the malformed MOV over a pipe returned 234 in both arms. Both tools decoded the same MOV from a file.
- A separate scanner compares the original FFmpeg implementation with bounded Vive views ending at a protected page. All 100,788 synthetic cases and 59 original packet or configuration arrays matched in regular and sanitized builds. The standard-library search also matched `memchr` on 1,020,033 cases per compiler and matched 800 independent reference searches with the borrowed inputs intact.
- Changing the marker, the selected VOP, the N-VOP size limit or the written marker byte changes the official AVI through the registered FFmpeg CLI. Changing the split from the second to the third VOP changes 11 of its 15 packets. Changing the N-VOP limit from 19 to 4 substitutes a seven-byte packet for the 6,427-byte packet at output index 12. Omitting a required discard refuses the source at the owner join.
- The three existing AVC, HEVC and VVC public client variants compiled from the fixture before and after its extension gave identical statuses, stdout and normalized stderr on all 761 cases. The combined pristine FFmpeg fixture emitted 945 packets and retained 900 across teardown.

## Time on the original recordings

The later `28177385` version moves the extradata marker decision into the checked initializer. A source edit that suppresses only this edit leaves all 15 public packet payloads unchanged but changes byte 45 of the original stream configuration. It also changes byte 257 of the complete remuxed AVI. Both Clang linkage modes and GCC ASan/UBSan matched the original media, ENOMEM paths and FATE. The time measurements below were taken on the earlier revisions. [Checked initialization results](policy-linux.json)

The first four-arm comparison used CPU 6 with sibling 7 parked. Every cell admitted 48 groups, two per permutation, and required at least 90% sibling idle. Each direct iteration replays the original extradata and ordered packet buffers through `av_bsf_send_packet` and `av_bsf_receive_packet`. Whole-command rows remux to a real seekable output. Every arm produced identical public filter and AVI bytes before timing. The table records the compiled archive paths at the two earlier revisions.

| Input and scope | Stock median | First Vive median | Wide-search archive median | Paired wide-search/stock median (IQR) |
| --- | ---: | ---: | ---: | ---: |
| Packed AVI, 15 packets through AVBSF | 10.80 µs | 15.77 µs | 7.55 µs | 0.699 (0.690–0.706) |
| Elementary MPEG-4, 42 packets through AVBSF | 177.13 µs | 285.82 µs | 147.24 µs | 0.827 (0.817–0.844) |
| Complete packed AVI remux | 2.081 ms | 2.069 ms | 2.088 ms | 1.006 (0.975–1.041) |
| Complete elementary MPEG-4 remux | 5.104 ms | 5.097 ms | 5.166 ms | 1.008 (0.982–1.029) |

With caller-local code at `6ef41fbc`, median filter time relative to stock was 0.668 (IQR 0.659–0.685) on the packed AVI and 0.822 (0.806–0.864) on the elementary stream. Whole-remux medians were 0.996 (0.976–1.013) and 0.995 (0.973–1.006). Each cell admitted 48 groups across all 24 permutations of stock, current archive, caller-local and the initial scalar archive. [Corrected timing rows](caller-local-timing.tsv)

The codec-specific scanner fell from 561 to 528 o200k tokens. The reusable search adds 324 tokens and is available to other callers. The checked filter itself uses 713, the current C adapter 1,260 and the public header 324. FFmpeg's original full filter file uses 1,573. These counts include comments and declarations in each independently reported scope. This source landed after the eleventh release was frozen. [Original per-source results](linux.json) · [Original timing rows](timing.tsv)

## Reproduction

Use the FFmpeg codeload archive for `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, and a Core compiler with status-only C exports. Put NASM on `PATH`. In the repository root, set `W` to a fresh directory, `ARCHIVE` to that tarball, `CORE` to the built compiler/runtime directory and `SAMPLES` to the original FATE media root.

```sh
p=ports/ffmpeg/bsf/mpeg4_unpack
python3 "$p/build.py" stock --archive "$ARCHIVE" --core "$CORE" --out "$W/stock" --cc clang-18
python3 "$p/build.py" vive --archive "$ARCHIVE" --core "$CORE" --out "$W/local" --cc clang-18 --local-exports
make -C "$W/local/vive" SAMPLES="$SAMPLES" fate-mpeg4-bsf-unpack-bframes fate-mpeg4-packed
python3 "$p/check.py" --stock "$W/stock/stock" --vive "$W/local/vive" --work "$W/api" --original "$SAMPLES/mpeg4/packed_bframes.avi"
python3 "$p/controls.py" --build "$W/local/vive" --work "$W/changes" --original "$SAMPLES/mpeg4/packed_bframes.avi" --core "$CORE" --cc clang-18 --local-exports --report "$W/controls.json"
```

`scan_check.py` takes the stock build, core, native compiler and original files. `products.py` performs the complete file and pipe comparisons. `bench.py` takes stock, archive, local and optionally a previous checked build along with the two original files and a reserved CPU. The functional sanitizer build adds `--cc gcc --sanitize` to the same build and test commands where applicable.
