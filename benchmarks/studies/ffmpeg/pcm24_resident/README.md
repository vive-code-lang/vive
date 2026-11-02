# Resident PCM24 AVCodec batches

Each process opens FFmpeg's registered signed big-endian 24-bit PCM codec, prepares 327,680 mono samples, and checks every output byte in an untimed pass. The clock covers AVCodec send, receive and output release for packets of 160 or 4,096 samples. Input construction, verification and process startup stay outside that interval. [Original timing client](https://github.com/vive-code-lang/vive/blob/e60435bcabef21a541954ec597a77a9e815063cc/ports/ffmpeg/upstream/pcm24_timing.c) · [Results](RESULTS.md)

```sh
./benchmarks/bench study ffmpeg-pcm24-resident-memcpy --history
./benchmarks/bench study ffmpeg-pcm24-resident-frozen --direction decode --size 4096
./benchmarks/bench study ffmpeg-pcm24-resident-counted --direction decode --size 4096
```

| Study suffix after `ffmpeg-pcm24-resident-` | Roles |
| --- | --- |
| `pair` | Original stock C and checked SDK-macro maps, with the original 128-batch schedule available. |
| `memcpy` | Stock, checked SDK macro and the original direct ISO C copy, with all 216 original batches available. Both checked variants use the same registered codec and the SDK's own C compiler. |
| `frozen` | The original checked `pcm24.vive` under each frozen issuer, plus the Clang C++ and Rust packet implementations used in the native suite. All four programs use the same checked FFmpeg codec translation unit and timing client. |
| `counted` | Post-unification checked maps, one element-counted loop intervention, Clang C++ and Rust. The intervention uses the element count already validated by the shipping map, retaining the byte operations and public admission. |

Use `--check-only` for a single graded batch per direction, size and role. The registered foreign controls also check one valid conversion, invalid input length, short destination, overlapping buffers and empty input through the map ABI. Use `--recorded` for the complete historical pair or triple. Frozen and counted clocks accept `--cycles`, `--blocks` and `--seed`. `--cpu` and `--sibling` enable per-group admission on a reserved physical Linux core. For a Valgrind diagnosis, run the frozen or counted selector with `--instructions`. Its marked span is the public packet conversion during both the byte-checking pass and one timed pass. The AVCodec wall clock is a separate observation.

The first source build uses Lean 4.19.0, a C compiler and the original FFmpeg 8.1.1 Git source. Frozen and counted roles also need Clang C++ and Rust. `--stage-only` restores the relevant public Git sources without building. `--cache` retains products and `--work` selects the output report. To reuse prepared inputs, pass the stock/checked FFmpeg SDK directory with `--products` and built Core directories with `--before-core` and `--after-core`. The four `before-{decode,encode}_s24be.c` and `after-{decode,encode}_s24be.c` files from a frozen source build can be reused on another architecture with `--issued-maps`. The host compiler uses the matching public runtime headers and builds fresh native objects.

On the original Mac, `--retained-images` takes the historical stock/vive/direct-control directory. It runs the unchanged timing client inside the three complete original Mach-O programs through their exported AVCodec entry points. This route works when cleanup removed the static libraries. The ordinary source build links the timing client against the SDK's static libraries. The separate native cases `pcm24-{decode,encode}-{160,4096}` time packet conversion itself. [Native controls](../../../../benchmarks/cases/ports/ffmpeg/audio/audio_convert) · [Registered artifact size study](../reservation_products/audio/pcm24-artifacts/README.md)
