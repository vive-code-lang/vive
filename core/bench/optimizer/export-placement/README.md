# Inlining a checked entry into a C caller

Keep the C compiler’s ordinary inlining policy as the default for caller-local exports. Forcing the private JPEG-LS worker into its checked wrapper helped a real decoder. The same directive increased code size under GCC when several callers used that entry. Forcing the public wrapper and the private worker together produced the largest growth in the caller-count experiment.

A local Vive export has two functions relevant here. The public wrapper checks the C arguments, calls a private worker, and publishes output words on success. The worker executes the checked program. Both normally use `static inline`. This experiment varied the inlining directive on those functions separately. It kept all argument checks and the worker’s control flow. [Emitter](../../../Vive/Values/Native.lean) · [Host wrapper](../../../Vive/Values/Native/HostABI.lean)

## JPEG-LS decoder and encoder

The FFmpeg team changed only the declaration and definition of the private regular-context worker in a checked header produced for their `490e676f` package. They ran four streams and admitted six groups for each of six execution orders per input and workload. Across those inputs the paired median CPU ratios for hinted versus ordinary Vive were 0.890–0.968 in the resident decoder and 0.952–0.962 for the full command. Stock FFmpeg was still faster on all eight medians. These are the FFmpeg team’s original physical runs. [Paired groups](results/application.tsv) · [All 292 attempted groups, including rejected groups](results/application-samples.tsv)

I recompiled the actual decoder and encoder translation units. Under Clang 18 `-O3`, the hinted decoder’s 378-byte private worker disappeared and its caller grew from 390 to 626 bytes. Total executable sections of the decoder object fell from 8,970 to 8,820 bytes. The encoder grew from 6,856 to 6,872. The recompiled decoder and encoder had the same executable-section bytes as the corresponding original Clang objects in both arms. The original linked `ffmpeg` and `ffprobe` each lost 128 bytes of executable code. The stripped file lengths stayed the same. [Linked products](results/linked.tsv)

## Caller counts and holdouts

Each synthetic caller uses the same real checked entry with a distinct offset and error value. The zero-caller control uses only the unrelated downscale export. With 16 call sites the sizes diverged as follows. The numbers sum all executable text sections of the object, in bytes. [All 144 object rows](results/objects.tsv)

| Compiler and flags | Ordinary | Force worker | Force wrapper | Force both |
| --- | ---: | ---: | ---: | ---: |
| Clang 18 `-O3` | 3,946 | 1,833 | 3,946 | 6,354 |
| GCC 13 `-O3` | 10,533 | 12,393 | 7,047 | 10,498 |
| Clang 18 `-Os` | 4,836 | 1,728 | 4,836 | 6,212 |
| GCC 13 `-Os` | 2,662 | 2,662 | 6,890 | 10,510 |

The zero-caller control kept identical text bytes in all four compiler profiles. The registered Golomb encoder also kept identical text when only the unused decode worker received the hint. On the registered JFIF filter, forcing the write worker shrank Clang `-Os` output by 81 bytes and grew GCC `-Os` output by 14 bytes. On the DefraDB host, forcing the Limit worker added 16 bytes under Clang `-O3` and 9 under `-Os`. The backward cursor kept its size under both compilers. Those holdout figures measure code size only.

Each of twelve direct JPEG-LS executable controls compared 386,234 regular updates, 46,720 downscales and 80 protected-view cases against the original FFmpeg routines. They also exercised four extreme inputs. Four of the twelve used ASan and UBSan. Each of twelve DefraDB controls checked 1,512 calls, including incomplete frames, error returns and output preservation. The DB calls use the production Vive policies and a C test host. [DB policies](../../../../ports/defradb/native_query/borrowed.vive) · [Test host](db_host.c)

## Reproduce

From the repository root, with the Core compiler built and Clang 18, GCC 13 and GNU binutils installed, run the DefraDB check and caller-local size comparison.

```sh
python3 core/bench/optimizer/export-placement/replay.py --core core --output placement.tsv
```

Pass `--jpeg-header /path/to/checked.h` to add the one-, four- and sixteen-caller comparisons and the zero-caller control. Supply the original header with its adjacent runtime headers to reproduce that cohort. Alternatively, `--jpeg-source /path/to/contexts.vive` uses the supplied compiler to render the checked header. The historical media packages were `490e676f` for adaptive contexts, `fc674c2c` for Golomb coding and `6ef41fbc` for JFIF. The DB header came from the `99a73471` compiler and the `e6629e36` copy of the published policy. A compiler from another revision can make a different placement decision. [Standalone replay](replay.py)

