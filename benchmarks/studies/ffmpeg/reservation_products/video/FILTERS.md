# Registered Stack, Tile and Untile graphs

The retained FFmpeg 8.1.1 clients supply real AVFrames to a single-threaded AVFilter graph and read every returned frame. They warm the graph before recording its thread CPU and monotonic wall time. The original clients check complete images before and after their marked interval. A separate source-built verification client checks every active pixel of every Stack frame, Tile mosaic and emitted Untile tile against independently computed colors and coordinates. The marked Callgrind receivers collect instructions around the same graph operations.

| Registered graph | Shapes | Warm clock interval | Guest-instruction interval |
| --- | --- | --- | --- |
| Stack | hstack, vstack and xstack, RGB24 or YUV420P, 320×180 or 1280×720 | 16 complete output frames | 4 output frames |
| Tile | RGB24 or YUV420P, 160×96 in a 2×2 grid with or without a retained tile, or 320×180 in a 4×4 grid | 8 mosaics | 2 mosaics |
| Untile | RGB24 or YUV420P, 320×192 or 1280×720, 2×2 or 4×4 grids | 16 complete input frames and 64 or 256 emitted tiles | 5 input frames and 20 or 80 emitted tiles |

The original clock intervals processed 48 Stack outputs, 24 Tile mosaics and 64 Untile inputs. The bounded receivers retain the original graph, dimensions and independent output checks. Child process wall, user and system CPU, faults and switches remain separate from the resident graph clocks.

From the repository root, stage and build one family against the pinned FFmpeg archive. The same commands accept `tile` or `untile`.

```sh
prepare=benchmarks/studies/ffmpeg/reservation_products/prepare.py
video=benchmarks/studies/ffmpeg/reservation_products/video
python3 "$prepare" stage stack --sources "$SOURCES"
python3 "$prepare" build stack --sources "$SOURCES" --cache "$CACHE" --archive "$FFMPEG_ARCHIVE"
./benchmarks/bench study ffmpeg-port-stack --cache "$CACHE" --sources "$SOURCES" --job hstack-rgb24-320 --rounds 8 --cpu "$CPU"
python3 "$video/filter_graphs.py" stack instructions --cache "$CACHE" --cpu "$CPU" --artifacts "$OUT/stack-ir"
```

The source-built programs compare stock, the preceding checked registration and both frozen Core compilers. The standalone receiver also accepts repeated `--program ARM=RESIDENT` options for the returned R32 component, R33 rectangular and envelope programs, the two original Tile providers, or the original selected and cached Untile programs. Its `clock` mode accepts repeated seeds. Its `instructions` mode preserves the complete Callgrind files for every arm and shape.

[Stack client](stack/registered.c) · [Tile client](tile/registered.c) · [Untile client](untile/registered.c) · [Graph receiver](filter_graphs.py)


Two seeds on the Xeon Platinum 8573C measured checked hstack at 1.294× and 1.306× stock thread CPU for 320×180 YUV420P, and xstack at 1.308× and 1.295×. The previous compiler had a similar cost on those cells. The four-frame hstack instruction region used 574,336 instructions after unification and 197,672 in stock. The original returned rectangular alternative used 393,148 against its matched stock's 198,024. [Stack clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/stack-registered-clocks.json.gz) · [Stack instructions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/stack-guest-instructions.json.gz) · [Complete output verification](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/filter-all-outputs.json.gz)
