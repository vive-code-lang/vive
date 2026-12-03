# Audit the C implementation in an FFmpeg build

A registered command can include both a Vive worker and upstream C algorithms. This audit compares the preprocessed C definitions in a stock and patched build, then traces generated workers into the linked programs. It identifies retained C bodies and candidate files for further porting. A call trace or refusal test establishes which implementation a particular input reached. [Port acceptance criteria](PORTING.md) · [Paired build](upstream/media.md#build-and-compare)

## Run the audit

Run from `ports/ffmpeg/` with absolute paths for the inputs and output. Set `STOCK` and `PRODUCT` to the configured stock and product FFmpeg directories containing their sources, dependency files, objects and original compile recipes. `VIVE_TREE` is the exact Vive source snapshot used for the product. `PROVIDERS` is its retained C/object/archive directory. Set `OUT` to an audit output directory. Set `LLVM_INCLUDE` to the Clang Index include directory, `LIBCLANG_DIR` to the library directory and `LLVM_OBJDUMP` to the disassembler executable. Use a libclang that can read output from the build compiler. The example assumes an Apple build with all three programs. Omit `--apple-link-maps` on other platforms and `--program ffplay_g` if the player was disabled.

```sh
mkdir -p "$OUT"
cc -I"$LLVM_INCLUDE" definition_cursors.c -L"$LIBCLANG_DIR" \
  -Wl,-rpath,"$LIBCLANG_DIR" -lclang -o "$OUT/definition-cursors"
python3 inventory_definitions.py --stock-build "$STOCK" --product-build "$PRODUCT" \
  --cursors "$OUT/definition-cursors" --provider-root "product=$PROVIDERS" \
  --provider-root "sources=$VIVE_TREE" --out "$OUT/definitions"
python3 inventory_checked.py --tree "$VIVE_TREE" --providers "$PROVIDERS" \
  --build "$PRODUCT" --program ffmpeg_g --program ffprobe_g --program ffplay_g \
  --objdump "$LLVM_OBJDUMP" --include-foreign --apple-link-maps --out "$OUT/workers"
```

`--unit libavutil/adler32.c` restricts the definition pass. `--symbol vive_adler32_update` restricts the worker replay. External trust is opt-in and each grant appears in the worker CSV.

The definition pass writes `definitions.csv.gz`, `source-queue.csv`, `registry-options.csv`, `config-flags.csv`, `public-apis.csv`, `assembly.csv`, `objects.csv` and separate translation-unit and public-header diagnostics. The worker pass writes `workers.csv`, candidate exports with diagnostics, and optional linker maps and replay comparisons. Keep full tables and binaries in the run’s artifact directory.

## Recorded audits

The [November 18 audit](checkpoints/2026-11-18/combined-988.md#open-correctness-and-source-coverage) covers the 988-package build and includes source queues for that revision for M5 and Xeon. The November 17 measurements below describe the earlier snapshot.

The November 17 Apple M5 Max build still compiled 17,205 primary-file C function bodies identical to stock after preprocessing. Its 5,341 passing FATE reports cover the configured product’s behavior. The build used FFmpeg 8.1.1 (`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`) and the Vive snapshot at `5d987402c849` with the follow-up edits in the product’s `sources.json`.

## Definitions and public entry points

Clang parsed every selected C translation unit on both sides without a diagnostic error. The union was 2,174 objects. The product included 2,091 original C source files plus additional provider objects. The comparison takes the body or initializer from Clang’s definition range in each preprocessed unit. It preserves expanded macros and selected conditional branches. Equal bodies can call different implementations.

| Primary source observation | Functions | Data declarations and initializers |
|---|---:|---:|
| Identical in both builds | 17,205 | 6,376 |
| Different in the same file | 965 | 129 |
| Present only in the stock file | 3,782 | 233 |
| Present only in the product file | 120 | 57 |

Included headers and templates contributed 137,377 equal function instances. A shared header produces an instance in every translation unit that includes it. Product provider headers contributed 27,016 additional function instances. The report records same-named definitions that moved between files. For example, the public `av_aes_init` moved from `libavutil/aes.c` to the provider’s `aes_adapter.h`, where it copies state and invokes the checked schedule worker. A removed stock definition alone leaves its replacement unverified.

Each build’s install recipe selected 142 source headers. Thirteen headers on each side required unavailable platform or SDK declarations. The remaining product headers exposed 1,037 function prototypes, 66 inline functions and 10 external data declarations. Of the 1,037 prototypes, 528 had a product definition with a stock-identical body, 397 resolved to a provider header, 102 to a changed or added FFmpeg definition, and 10 had no observed external C definition. The latter were two JNI and eight VideoToolbox declarations. This inventory covers function bodies and data. Public macros, types, hardware execution and code paths hidden by this configuration need other evidence.

The following cases illustrate the separate provenance categories.

| Definition in this build | Evidence and remaining boundary |
|---|---|
| `av_camellia_crypt` and `av_camellia_init` | The M5 objects emitted the original cipher and key schedule. The subsequent [Camellia port](avutil/camellia/README.md) qualified separately. |
| `av_adler32_update` | The active C wrapper has one direct worker call. A fresh export of `core/std/adler32.vive` reproduced the generated C, object and selected archive member. Disassembly of the final ffmpeg caller branches to the worker. All 89 arm64 instructions in that worker match the regenerated object. |
| `file_close` | This C function calls the OS `close` and translates `errno`. The source and product object both retain the boundary. |
| `ff_vector_fmul_neon` | The configured AArch64 assembly object retains the upstream NEON implementation. The report lists 59 direct assembly objects with their source text comparison and symbols. |
| `ff_h264_cabac_tables` | The original 1,343-element data declaration and initializer survive. The `ff_vf_null` registry descriptor is another data definition. Neither observation counts as an algorithm conversion. |

## Checked worker evidence

The replay found 3,579 distinct named worker symbols across 3,593 retained object entries with adjacent C source. It tried matching names against Surface source, invoked the snapshot’s native compiler, and compared actual outputs. Each row below satisfies the preceding evidence requirements.

| Evidence obtained | Worker object entries |
|---|---:|
| Regenerated byte-identical C from a Surface module | 2,150 |
| Also recompiled a byte-identical object | 1,740 |
| Also matched that object to a member of a selected archive | 1,725 |
| Also traced the member to a symbol in an original program | 1,557 |

The last group contains 1,556 distinct symbols. Apple’s linker identified the supplying archive member in fresh link maps. All 14 Mach-O sections in each replay matched the original program’s section layouts and contents, and each reported symbol had the same address in the original executable. Whole-file bytes differed. Of those 1,557 entries, 1,139 needed recorded foreign-module declarations and 418 needed no host grant during replay. The entry instructions also matched directly between object and program for 325 entries. The link map accounts for linker relocation when entry bytes differ.

Another 1,443 object entries lacked an automatically reproduced export. Multiple entries can refer to one root. This method does not resolve every renamed root, special export setting, or separately compiled adapter. A matched worker proves the named implementation was present at that level. Whether a public API delegates every operation, takes a fallback or invokes a trusted host algorithm requires inspecting its caller and callees.

## Work remaining by owner

The largest queues ranked by stock-identical primary functions were `libswscale/output.c` (304), `libavformat/movenc.c` (211), `libavformat/mov.c` (190), `libavcodec/qpeldsp.c` (162), `libavfilter/vf_lut3d.c` (140) and `libavfilter/vf_xfade.c` (139). The source queue includes the owning library and registration or Makefile roles. The object column shows the configured consumer of a template or shared source.

Of 2,304 registry roles, the product enabled 1,804 and disabled 500. The configured-out queue comprises 105 decoders, 99 encoders, 77 hardware accelerators, one parser and one bitstream filter for the codec owners. Filter owners have 153, protocol owners 25, device owners 19 inputs and 10 outputs, and container owners eight demuxers and two muxers. The raw option rows list declared dependencies, alternatives, selections, conflicts and observed configuration values. Of 3,552 source files considered across the seven libraries and fftools, 2,150 served as direct inputs, 78 appeared only as includes, and 1,324 had no observed product dependency. A file absent from this build may belong to another architecture, SDK or configuration.
