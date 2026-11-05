# N64 ADPCM literal calls in the registered decoder

The original program calls a checked prediction worker eight times per vector. The selected compiler asks Clang to inline lanes four through seven. The table measures the real FFmpeg decoder callback on one block and on two packets containing all 803 blocks of the author’s VADPCM recording. The input contains 7,227 compressed bytes. All checked products and the corrected native C decoder reproduce the 12,848 signed PCM samples.

| Registered provider | Provider text bytes | One block Ir | Two packets, 803 blocks Ir |
|---|---:|---:|---:|
| Original parent | 4,889 | 9,915 | 1,656,135 |
| Original selected | 4,953 | 9,073 | 980,009 |
| Before unification | 4,953 | 9,073 | 980,009 |
| After unification | 4,953 | 9,073 | 980,009 |
| Inline lanes 0–3 only | 4,873 | 9,921 | 1,660,953 |
| Inline lanes 4–7 only | 4,953 | 9,073 | 980,009 |
| Inline all eight lanes | 5,001 | 9,089 | 992,857 |
| Corrected native FFmpeg C | | 9,163 | 592,505 |

Each instruction count repeated exactly twice under Valgrind Callgrind on a Xeon 8573C. Seven checked providers and the pristine decoder also passed all 49 original positive, refusal, retained-frame and allocation-failure histories. The pristine upstream decoder’s waveform differs from the author recording. The corrected native control checks both independent PCM outputs.

The original compiler change saves 842 instructions on one block and 676,126 across the recording. The upper-four intervention reproduces the selected compiler’s entire object. Pre- and post-unification emit byte-identical objects for this source. The post-unification decoder still uses 65.4% more instructions than corrected FFmpeg C on the full stream. Its eight-lane worker accounts for 889,724 of the 980,009 instructions. The one-block comparison alone misses that gap. [N64 vector reconstruction](https://github.com/vive-code-lang/vive/issues/225)

The rebuilt SDK adds 186 instructions to each archived checked callback observation. The dynamic loader’s first symbol lookup accounts for all 186, with 165 additional instructions in `do_lookup_x` and 21 in `strcmp`. With eager ELF binding, archived and rebuilt products agree exactly at 7,261/1,653,481 for the parent and 6,419/977,355 for the selected compiler. The rebuilt SDK links zlib for other registered codecs. Preloading zlib into the archived image accounts for 129 of the 186 instructions.

The prepared default checks seven retained histories and counts one block in 4.80 seconds. Check-only took 3.95 seconds. See the [replay commands](../../../../studies/core/literal_calls/README.md) and [per-repetition counts, complete histories and loader controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/ffmpeg-n64-literal-calls.json.gz).
