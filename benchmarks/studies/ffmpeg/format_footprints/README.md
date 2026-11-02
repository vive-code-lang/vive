# FFmpeg format product footprints

These receivers build the original image2, imagepipe and MOV products, measure their files or registered ELF code sections, then compare the complete packet output of their public callers. Run the image2 study on Darwin arm64 and the other three on Linux x86-64.

```sh
./benchmarks/bench study ffmpeg-image2-macho-footprint
./benchmarks/bench study ffmpeg-imagepipe-elf-footprint
./benchmarks/bench study ffmpeg-mov-helper-elf-footprint
./benchmarks/bench study ffmpeg-mov-dispatcher-elf-footprint
```

Cold preparation needs the pinned Lean 4.19.0 toolchain, Clang, GNU Make and the host's object tools. Linux also uses `objdump` and `readelf`. The first invocation retrieves FFmpeg n8.1.1 at `239f2c733` and builds the required products. Set `VIVE_BENCH_FFMPEG_FORMAT_FOOTPRINTS` to share a prepared cache. The preparer restores the source from public Git ancestors and the bundled MOV source deltas. A shallow checkout can retrieve the pinned public revisions from its origin. [Source preparation](prepare.py) · [Cold public-source observations](source-qualification.json)

## Darwin image2

The builtin FFmpeg profiles register 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. The preceding hybrid uses the original stock image reader with the selected profile’s other checked providers. The receiver verifies that the standalone reader object is the archive member linked by the programs. It checks the registered packet function and demuxer symbols, then makes eight valid, empty and oversized reads per arm. Every valid read returns the same full PPM. Both historical uncorrected arms accumulate eight descriptors on the refused sequences, while the corrected arm accumulates zero. [Original product sizes](https://github.com/vive-code-lang/vive/blob/9f8569c52/ports/ffmpeg/results/io/image2/macos-build.json) · [Registered caller](https://github.com/vive-code-lang/vive/blob/9f8569c52/ports/ffmpeg/results/io/image2/check.py)

| M5 arm | img2dec.o bytes | libavformat.a bytes | ffmpeg bytes | ffprobe bytes |
|---|---:|---:|---:|---:|
| Original stock | 34,864 | 4,562,064 | 21,954,936 | 21,763,256 |
| Fresh stock | 34,864 | 4,562,064 | 21,954,936 | 21,746,744 |
| Original corrected | 34,824 | 4,564,880 | 22,055,992 | 21,847,816 |
| Fresh corrected | 34,824 | 4,564,856 | 22,055,992 | 21,847,816 |
| Original preceding hybrid | 34,864 | 4,564,920 | 22,055,992 | 21,847,816 |
| Fresh preceding hybrid | 34,864 | 4,564,896 | 22,055,992 | 21,847,816 |

The original used Apple Clang 21 build `2100.3.34.2`. The fresh build used `2100.4.1.1`, compiled all three reader objects and relinked all three archives and both programs per arm. Its two hybrid products reused the retained original peer provider archives. The cold preparer rebuilds those peer providers from the pinned public Vive sources. [Fresh M5 observations](qualification-m5.json)

## Linux imagepipe and MOV

The ordinary LGPL imagepipe receiver measures the checked provider archive and the registered `.text` of `libavformat/img2dec.o`. The historical values were 49,990 and 7,461 bytes. The warmed receiver checks all 35 imported providers and 36 named demuxers, then compares the full authored PNG packet and all 9,216 RGB bytes through both file and stdin. The separate portability check reissues all 37 providers with ordinary and ASan/UBSan flags. The original archives measured 49,990 and 177,218 bytes. The fresh instrumented archive measured 177,922 bytes. Relocating the same generated C to a shorter scratch directory produced 176,626 bytes because sanitizer metadata embeds the C filenames. [Original qualification](https://github.com/vive-code-lang/vive/blob/2850ab0bd/ports/ffmpeg/imagepipe/qualification.json) · [Linux measurements](qualification-linux.json)

The standalone MOV helper at `e666b9e83` measured 49,144 bytes. The later `8ba5c2a87` revision repaired partial reads and forward pipe behavior and supplied the named helper in the dispatcher comparison. The full MOV dispatchers at `9c0906ba1` measured 1,023,488 bytes for the native program and 7,106,560 bytes for the FFmpeg-linked program. We reproduced the linked extent with the restricted `127e50cc` substituted media SDK and the historical `--parallel-recode` build. The serial dispatcher with those same libraries measured 7,044,672 bytes. The unrestricted stock FFmpeg used to compare packet output is a separate build. Each replay reads or copies the same 19 H.264 packets through a real file and stdin and compares the complete 31,358-byte packet tape with stock FFmpeg. The helper also checks every public stream and packet field. The fixture was reissued with the original 64 × 40 frame generator and Ubuntu FFmpeg 6.1.1-3ubuntu5 libx264 command. [Original standalone qualification](https://github.com/vive-code-lang/vive/blob/babc3a51a/ports/ffmpeg/mov/linux-results.json) · [Standalone source delta](mov-helper.patch) · [Dispatcher source delta](mov-dispatcher.patch) · [Original dispatcher sizes](original-mov-dispatcher.json) · [Linux measurements](qualification-linux.json) · [Historical media SDK](https://github.com/vive-code-lang/vive/blob/b883cb505/ports/ffmpeg/results/combined/127e50cc-linux/README.md)

The Vive sources in the recovery deltas retain their Apache-2.0 WITH LLVM-exception terms. FFmpeg code in the restored source and patch context retains its upstream notices. The H.264 fixture depicts the original generated planes. [Project license](../../../../LICENSE) · [FFmpeg license](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)
