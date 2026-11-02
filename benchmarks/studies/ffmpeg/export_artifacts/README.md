# FFmpeg procedure exports

These studies recover the source, Core compiler and native object from experiments on disc PCM, transcode, remux and encoding. The disc studies measure the ELF machine-code section and relocations. The transcode and resource-form studies measure the complete object and compare source forms at a common C input path. [Original scopes and commands](../../../coverage/ffmpeg-export-artifacts.json)

| Study | Default run | Complete run |
| --- | --- | --- |
| `ffmpeg-exports-disc-literals` | Blu-ray decode across four literal/copy forms | `--all` adds Blu-ray encode and DVD encode/decode |
| `ffmpeg-exports-disc-forwarding` | Blu-ray decode across four admitted ownership forms | `--all` selects all four exports |
| `ffmpeg-exports-transcode-ergonomics` | All eleven original transcode forms | Each produces an optimized and a sanitized object |
| `ffmpeg-exports-native-recoder` | Nominal-input MPEG-4 recoder | `--all` adds its single-owner and stream-gated source forms |
| `ffmpeg-exports-recoder-unification` | Nominal-input recoder with both Core issuers | `--all` compares all three optimized ELF objects |
| `ffmpeg-exports-resource-forms` | Six transcode forms | `--all` adds both remux generations and the encoder. Use `--workload encode` for the encoder alone |

```sh
./benchmarks/bench study ffmpeg-exports-disc-literals --all --cc gcc --artifacts /tmp/disc-literal
./benchmarks/bench study ffmpeg-exports-transcode-ergonomics --artifacts /tmp/transcode-forms
./benchmarks/bench study ffmpeg-exports-native-recoder --all --artifacts /tmp/recoder-forms
./benchmarks/bench study ffmpeg-exports-resource-forms --workload remux_clock --artifacts /tmp/remux-forms
```

Preparation uses public Git source, Lean 4.19.0 and a C compiler. The original resource-form generator uses tiktoken to select its source rewrites. Pass `--tokenizer-env /path/to/venv` or set `VIVE_BENCH_TOKEN_ENV` to the Python environment containing tiktoken. The disc observers also use GNU objcopy and objdump on Linux. Resource-form expansion uses tiktoken 0.13.0 through the original experiments. Supply `--cache DIR` to keep prepared compilers and `--artifacts DIR` to keep the expanded modules, emitted C, objects and report. The disc and transcode runners accept an existing `--native-c PATH`. The resource-form runner accepts the original tool directories through `--forms-bin-dir` and `--encode-bin-dir`. Both compilers can also be built from their public pins.

The disc replays reproduced all 144 literal and 160 ownership observations with the original GCC family. On M5, all eleven transcode forms and all nineteen resource-form exports reproduced the original C sizes, optimized object sizes and paired equivalence grades. Sanitized objects carry source-location metadata. Changing only the C file's path produced 7,536- and 7,632-byte instrumented objects from identical source, while the two optimized objects were byte-identical at 2,376 bytes. The original resource study used an earlier Apple Clang 21 build. Compare complete object extents on a named compiler, format and source path. [Fresh measurements](qualification.json)

The literal and forwarding source packs include the recovered experimental alternatives and the checked production forms. Two forwarding sketches failed admission and remain in the source accounting. The separate token receiver counts the original source bytes and both tokenizers. [Source cost](../authoring/release_source)

The native recoder study issues `recode_mpeg4` with each source form's declaring modules. The first form uses one binding module. The gated and nominal-input forms use separate media and encoder grants. On M5 the complete emitted C matched all seven retained release, diagnostic and sanitizer copies at 42,275, 43,267 and 44,185 bytes across the three forms. [Recoder sources and original receipt](recoder/study.json)

The unification study applies the original Core source migration, which removes the storage import from each declaring module. Clang 18 emitted the same 5,888-byte ELF object before and after unification for each source form, including its 2,096-byte machine-code section and relocations. The later issuer emitted 2,727 fewer C bytes per form. Run `./benchmarks/bench study ffmpeg-exports-recoder-unification --all` on Linux with Lean, Clang and GNU binutils. Pass `--sources` to reuse the shared FFmpeg issuer cache. [Measured source and object fields](qualification.json)
