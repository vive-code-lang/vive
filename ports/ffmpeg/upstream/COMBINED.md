# G.711 and QOI in one FFmpeg build

`combined.py` exports both checked codecs, applies the [G.711 patch](vive-g711.patch) and [QOI patch](qoi.patch) to the same pinned FFmpeg 8.1.1 source, and builds a separate unmodified control. Both builds use the same compiler, formats and filters. The substituted build enables `--enable-libvive-g711`, `--enable-libvive-qoi`, and FFmpeg’s `--enable-version3` option. Build products and generated FATE fixtures stay in the ignored research cache.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/upstream/combined.py --report .research-cache/ffmpeg/combined.json
```

On x86-64, place NASM on `PATH` for FFmpeg’s assembly optimizations. `--out` selects a new build root. The runner exports all four G.711 procedures unless `--g711-lib` supplies a previously built archive. `--check-only` reruns the tests against an existing pair. The [individual G.711](README.md) and [QOI](QOI.md) builds each have their own directories.

The results below use Vive commit `03f6e1a1c7f4bfe6e516251a53689e27664217cf` and FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. We took the codec sources, runtime headers, both adapters, and their checkers from that Vive revision and added the combined runner. At this revision G.711 traversed packets with explicit Vive loops and used `tabulate` for its four scalar lookup tables. The FFmpeg patches each apply once to a fresh copy of the upstream source.

| Family | FATE targets on each executable |
| --- | --- |
| G.711 | `fate-acodec-pcm-alaw`, `fate-acodec-pcm-mulaw`, `fate-lavf-al`, `fate-lavf-ul`, `fate-seek-acodec-pcm-alaw`, `fate-seek-acodec-pcm-mulaw` |
| QOI | `fate-lavf-qoi`, `fate-lavf-qoipipe` |

The runner reads all eight FATE result files from each build. It also records the actual `ffmpeg_g` link dependencies and the three codec object files’ imported symbols. The substituted executable links both archives. Native `pcm.o` calls all four checked G.711 exports, and `qoidec.o` and `qoienc.o` call all four QOI exports. The checkers exercise those callback paths again with refusal and incorrect output lengths, including two real Vive color-cache allocation failures. QOI cross-decoding compares 13 complete images, 5,271,552 RGBA bytes and eight format/signed-stride cases per executable. G.711 compares both laws on every signed 16-bit value and every encoded byte in mono and stereo.

[macOS arm64 receipt](../results/combined/macos-arm64.json) · [Linux x86-64 receipt](../results/combined/linux-x86_64.json)

All eight targets passed on the stock and combined binaries on both hosts, for 32 FATE results. Each link and callback reported the same archive names, eight Vive exports, and four compiler-generated G.711 lookup tables. macOS used Apple Clang 21 and an exact-source Core compiler relinked with the system linker. Linux used Ubuntu Clang 18.1.3 and NASM 2.16.01 unpacked in a private build directory.

Use `combined.py --check-only` with `--stock-build` and `--vive-build` to inspect an existing pair without rebuilding it; `--report` chooses the new receipt.
