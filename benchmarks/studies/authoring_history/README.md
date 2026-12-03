# Source accounting and original compiler observers

To see exactly which text a token count covers, inspect the saved selection and its two tokenizer counts. This example reads the published counts for four editing exchanges using only Python 3.11+ from the repository root.

```sh
python3 benchmarks/studies/authoring_history/replay.py provider-editor-context --evidence-only
```

For actual model usage across authoring, repair and review, see the [KV authoring study](../kv_authoring/README.md).

For a fresh source or editor-token count, select an environment containing tiktoken with `--tokenizer-env /path/to/venv` or `VIVE_BENCH_TOKEN_ENV`. Omit `--evidence-only` to recount the archived text. Use `--help` to list the five selections supported by this reader.

The source studies recount the measured text with the original `cl100k_base` and `o200k_base` tokenizers. Each row identifies its source, the original selection, and the recorded result. Whole files, procedure bodies, selected declarations, comment-free forms and serialized editing context have different boundaries. The table lists selectors from the [frozen launcher](../../README.md#historical-performance-evidence). Its compiler observers require the source pins and toolchains described below.

| Study | Original observation |
| --- | --- |
| `authoring-six-check-control` | Complete stored-choice Core client, the same client with six guards, and the separately charged Surface source files. |
| `authoring-provider-editor-context` | Four retained editing requests and replies, selected sources, and disclosed input subtotals. The records contain no paid model execution or total agent-token bill. |
| `authoring-signed-nintendo` | Old and shared signed comparisons in the Nintendo history and directory modules, their changed procedures, the signed arithmetic addition and the retained shared header body. The published pre-sharing inline header has a recorded 928-byte extent and token counts. Its uncommitted source was absent from the original product packet and every surviving source revision containing the procedure. The receiver reports that row separately. |
| `authoring-wordtable-literals` | The original numeric and packed-literal WAVE/AIFF identifier tables. The 28 source selections cover declarations, files, mapped intervals and comment-free forms. Eight aggregate rows reproduce the original selections. |
| `authoring-staged-results` | Original, staged and expanded DPX/VC-3 procedures, the generated DPX reverse-drop control, and the original/staged ProRes and VP9 parser forms. The DPX rollback is reproduced by the original experiment's generator. |
| `authoring-staged-compiler` | Whole `nativeC` guest instructions for the original DPX and VC-3 exports. The three arms hold the source path fixed and cross the preceding compiler, the experimental compiler with the same source, and staged source. Generated C, headers and ELF object extents are observed separately for the measured root and its neighboring export. |
| `authoring-av1-value-ffi` | The direct fixed-value and pointer C return clients, their linked symbol extents, and twelve external/embedded regular exports under the two original compilers. |
| `core-flac-frame-emission` | The original checked FLAC encoder frame emitted from its source compiler. The full issued C is compared with the retained linked unit. |
| `core-aac-config-emission` | Actual AAC configuration C and static library issued from the original source and both historical compilers. |
| `core-latm-writer-emission` | Complete original LATM source, adapter, four emitted C files and registered static library. |
| `core-volume-provider-symbols` | S32/F32 plane-provider ELF symbols, the exact named opcode counts and source extents. The receiver also lists suffixed shift instructions separately. |
| `core-srt-mux-archives`, `core-rawformat-mux-archives` | Actual Clang release and GCC sanitizer archives from the original SRT and raw-format muxer exports. GCC records the generated filename in UBSan data, so the replay preserves the two original build path lengths. |
| `ffmpeg-mace-archive-members` | Six MACE codec members and twelve complete CLI images from the original FFmpeg release, Git and 37-caller combined profiles. Each product decodes a complete QuickTime movie and verifies its registry. |
| `defradb-counter-ffi-archive` | The original one-member numeric counter archive, linked and exercised on 2,169 wrapping-add operands. |

The missing inline Nintendo header has one archived source row with 928 bytes, 27 lines, 252 cl100k_base tokens and 255 o200k_base tokens. Its original comparison deltas remain attached to that row.

The MACE build reproduced all twelve FFmpeg and FFprobe image sizes and five of the six codec-member sizes. Its embedded Git member rebuilt at 8,456 bytes, compared with the recorded 8,320. An independent build under a longer package path produced the same six members, PCM and registries. Its checked combined FFmpeg grew from 7,917,256 to 7,921,352 bytes. Eight read-only strings containing build paths grew by 1,570 bytes in total, and the read-only section grew by 1,568. Every other section size and the other eleven program lengths matched. The counter operand archive reproduced 1,186 bytes with unbranded Clang 18.1.8. Ubuntu Clang 18.1.3 issued 1,202 bytes, and removing the compiler comment section made the two freshly built objects byte-identical.

The retained source files come from the original project revisions and experiment packets. [Source selections](sources.json) and [the checked source observations](../../README.md#historical-performance-evidence) identify the recoverable forms. The ordinary and staged ProRes/VP9 compiler-product measurements have their own [historical video study](../ffmpeg/video/README.md). The DPX and VC-3 compiler command uses the two original public Core revisions. The value-return compiler prepares the authentic earlier source from a public Core base and the retained Git diffs. The CPU and ELF studies require Linux with the recorded Lean toolchain, Clang 18 including compiler-rt, GNU binutils and Valgrind. They can also use already built original Core directories.

Restore archived study evidence with `python3 scripts/artifacts.py restore studies`; the historical index identifies the frozen source revision.
