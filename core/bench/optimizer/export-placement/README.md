# Inlining a checked entry into a C caller

Keep the C compiler’s ordinary inlining policy as the default for caller-local exports. Forcing the private JPEG-LS worker into its checked wrapper helped a real decoder. The same directive increased code size under GCC when several callers used that entry. Forcing the public wrapper and the private worker together produced the largest growth in the caller-count experiment.

A local Vive export has two functions relevant here. The public wrapper checks the C arguments, calls a private worker, and publishes output words on success. The worker executes the checked program. Both normally use `static inline`. This experiment varied the inlining directive on those functions separately. It kept all argument checks and the worker’s control flow. [Emitter](../../../Vive/Core/Native.lean) · [Host wrapper](../../../Vive/Core/Native/HostABI.lean)

## JPEG-LS decoder and encoder

The FFmpeg team changed only the declaration and definition of the private regular-context worker in a checked header produced for their `490e676f` package. They ran four streams and admitted six groups for each of six execution orders per input and workload. Across those inputs the paired median CPU ratios for hinted versus ordinary Vive were 0.890–0.968 in the resident decoder and 0.952–0.962 for the full command. Stock FFmpeg was still faster on all eight medians. These are the FFmpeg team’s original physical runs. [Paired groups](results/application.tsv) · [All 292 attempted groups, including rejected groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/optimizer/export-placement/results/application-samples.tsv)

I recompiled the actual decoder and encoder translation units. Under Clang 18 `-O3`, the hinted decoder’s 378-byte private worker disappeared and its caller grew from 390 to 626 bytes. Total executable sections of the decoder object fell from 8,970 to 8,820 bytes. The encoder grew from 6,856 to 6,872. The recompiled decoder and encoder had the same executable-section bytes as the corresponding original Clang objects in both arms. The original linked `ffmpeg` and `ffprobe` each lost 128 bytes of executable code. The stripped file lengths stayed the same. [Linked products](results/linked.tsv)

## Caller counts and holdouts

Each synthetic caller uses the same real checked entry with a distinct offset and error value. The zero-caller control uses only the unrelated downscale export. With 16 call sites the sizes diverged as follows. The numbers sum all executable text sections of the object, in bytes. [All 144 object rows](results/objects.tsv)

| Compiler and flags | Ordinary | Force worker | Force wrapper | Force both |
| --- | ---: | ---: | ---: | ---: |
| Clang 18 `-O3` | 3,946 | 1,833 | 3,946 | 6,354 |
| GCC 13 `-O3` | 10,533 | 12,393 | 7,047 | 10,498 |
| Clang 18 `-Os` | 4,836 | 1,728 | 4,836 | 6,212 |
| GCC 13 `-Os` | 2,662 | 2,662 | 6,890 | 10,510 |

The zero-caller control kept identical text bytes in all four compiler profiles. The registered Golomb encoder also kept identical text when only the unused decode worker received the hint. On the registered JFIF filter, forcing the write worker shrank Clang `-Os` output by 81 bytes and grew GCC `-Os` output by 14 bytes. On the DefraDB host, forcing the Limit worker added 16 bytes to Clang `-O3` executable sections, including 5 bytes in the named Limit function. Under `-Os` both grew by 9 bytes. Forcing the backward-cursor worker left the total size unchanged under both compilers. Those holdout figures measure code size only.

Each of twelve direct JPEG-LS executable controls compared 386,234 regular updates, 46,720 downscales and 80 protected-view cases against the original FFmpeg routines. They also exercised four extreme inputs. Four of the twelve used ASan and UBSan at `-O1`, with Clang 18 or GCC 13 instrumentation and GCC 13 sanitizer runtimes. Each of twelve DefraDB controls checked 756 Limit and 756 backward-cursor calls, including incomplete frames, error returns and output preservation. The DB calls use the production Vive policies and a C test host. [DB policies](https://github.com/vive-code-lang/vive/blob/e6629e3654cff9951412509c55eda814fb9e8308/ports/defradb/native_query/borrowed.vive) · [Test host](db_host.c)

## Repeating the size comparison with the public compiler

The tested `63038a3d` binary has the same compiler sources, native runtime, Lean configuration and entrypoint as published `e7b4298e`. With the original `490e676f` JPEG-LS source it emits a different checked header. For example, the private workers receive pointers to mutable-view descriptors where the historical header passed descriptors by value. Its DefraDB header was byte-identical to the earlier one.

We crossed the two JPEG-LS headers with both runtime versions. For a fixed generated header, changing the runtime left all 64 synthetic object sizes unchanged. For a fixed runtime, changing the generated header changed 51 of the 64 sizes. The 16-caller, worker-only Clang `-O3` case now went from 5,114 to 1,833 bytes. GCC `-O3` went from 12,641 to 12,928. This comparison isolates the generated header as a unit. It does not distinguish the effects of the individual code-generation changes inside it. [Crossed sizes](results/current.tsv)

In the real adaptive-context decoder, the current worker hint reduced Clang `-O3` text from 9,418 to 8,820 bytes and `-Os` text from 7,215 to 6,540. The encoder grew by 16 and 6 bytes respectively. GCC’s decoder and encoder sizes stayed fixed at each profile. Eight additional native checks, including four sanitizer builds, agreed with the original state and refusal controls. The eight physical timing cells above apply only to the original builds. [Current decoder and encoder sizes](results/current.tsv)

## Reproduce

From the repository root, with the Core compiler built and Clang 18, GCC 13 and GNU binutils installed, run the DefraDB check and caller-local size comparison.

```sh
./benchmarks/bench inputs defradb
python3 core/bench/optimizer/export-placement/replay.py --core core --output placement.tsv
```

Pass `--jpeg-header /path/to/checked.h` to add the one-, four- and sixteen-caller comparisons and the zero-caller control. Supply the original header with its adjacent runtime headers to reproduce that cohort. Alternatively, `--jpeg-source /path/to/contexts.vive` uses the supplied compiler to render the checked header. The historical media packages were `490e676f` for adaptive contexts, `fc674c2c` for Golomb coding and `6ef41fbc` for JFIF. The DB header came from the `99a73471` compiler and the `e6629e36` copy of the published policy. A compiler from another revision can make a different placement decision. [Standalone replay](replay.py)

## Selecting a worker by its export symbol

Compiler `03889273` accepts `nativeC export-local --inline-root C_SYMBOL` before the first input file. Repeat the option to select several exports in one header. It applies only to the ordinary private worker of each named export. The call still passes through its checked wrapper. The default output is identical to `2acd7896` for the 91 previously compiled exports in the comparison.

With `--issued-roots`, the replay also measures headers produced directly by the compiler. This run used the DefraDB policies from `2acd7896` and the original JPEG-LS source from `490e676f`. Each database executable checked 1,512 calls. With sixteen JPEG-LS callers at `-O3`, selecting `vive_jls_regular` changed Clang 18 object text from 5,114 to 1,833 bytes and GCC 13 object text from 12,641 to 12,928 bytes. The zero-caller controls and both compilers’ `-Os` objects kept their original sizes. For the database host at `-O3`, selecting Limit added 16 bytes in Clang and kept GCC’s text at 311 bytes. [All 100 object measurements](results/issued-roots.tsv)

