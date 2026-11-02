# Standalone WAVE INFO ownership

The f04dcd81e standalone WAVE command decodes ordered RIFF INFO tags into a checked vector, writes the selected values and releases its allocations on success or refusal. The original Linux release compared its complete file and pipe output with FFmpeg 8.1.1. The 2e61fd66 standalone comparator preserves the earlier host-owned implementation. [Original release record](history.json)

The default receiver measures the physical executable sizes of the Clang 18 release and GCC 13 ASan/UBSan programs. For each program it invokes the original allocation probe on the `scatter-0` tags, compares the full serialized LIST against stock, refuses every allocation in turn, truncates the input and refuses the output. Seven complete WAVE commands cover empty replacement, odd padding, file and pipe routes, and both sides of the 32 KiB stdout boundary.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/audio/wave-info/prepare.py --cache /tmp/wave-info
./benchmarks/bench study ffmpeg-wave-info-ownership --cache /tmp/wave-info
./benchmarks/bench study ffmpeg-wave-info-ownership --cache /tmp/wave-info --full --artifacts /tmp/wave-info-full
```

Preparation requires Linux, Lean 4.19.0, Clang 18, GCC 13, zlib, SDL2 and NASM. It restores the 2e61fd66 source through the existing WAVE volume recipe, applies the scoped f04dcd81e Git changes and restores the original e216a76f8 issuer through the existing SRT/PCM recipe. It builds the complete standalone programs without linking FFmpeg libraries. `--sources-only` performs the source reconstruction. `--stock`, `--native-c` and `--prior-app` accept the matching recovered products. The default comparator builds from the FFmpeg n8.1.1 Git source archive. [WAVE source revisions](source.json) · [Prior standalone program](../../../wave_pipeline/README.md)

The full receiver runs 24 inputs over file/pipe input, file/pipe output and default/bitexact identification. It compares the complete 192 outputs from each new build with stock and records how many the earlier program matched. It also runs the 64 earlier WAVE controls and captures output while stdin remains open. On Linux x86-64, GDB observes the checked metadata encoder's capture and output capacity on the large replacement case, and strace records its processes. The study reports functional, allocation and size observations. The original WAVE volume timings have their own receiver.

On the qualified Linux build, the release and sanitizer executables measured 1,084,168 and 8,086,248 bytes, respectively. Each observed 108 allocation refusals, two input/output refusals, a peak of 38 live allocations and zero remaining on every return. Both matched the complete stock output for all 192 INFO routes and 64 earlier WAVE controls. The previous standalone program matched 78 of the 192 INFO routes. Stock emitted 1,070 bytes before input closure. Both fresh standalone builds emitted 8,238, while the original release and sanitizer records observed 4,084 and 4,142. All held-open routes finished with the same 131,118 output bytes. [Qualification](qualification.json)

GCC embeds absolute C source paths in sanitizer diagnostics. Reissuing the same program from the longer `source-default` directory grew its read-only data by 6,688 bytes and its ELF by 8,192 bytes, to 8,094,440. Both complete sanitizer executables contain 293 absolute path strings. Rebuilding in the equal-length `cold0` directory restored the historical 8,086,248-byte extent. The Clang executable was byte-identical across directories, and both builds from the longer directory passed the full functional and allocation suite.
