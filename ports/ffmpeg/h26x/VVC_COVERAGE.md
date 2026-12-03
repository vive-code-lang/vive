# H.266 / VVC software decoding

The port installs checked Surface procedures in FFmpeg 8.1.1’s registered VVC parser, decoder and DSP tables. Applications continue to submit packets and receive `AVFrame` objects through libavcodec. Use the configured caller-object report to see which implementations a particular binary contains. [Combined build and qualification](qualify_vvc.py)

| Decoder stage | What the code does |
| --- | --- |
| Bitstream and pictures | The parser splits access units. Coded-bitstream readers parse H.266 syntax. The decoder derives parameter sets, binds reference lists, manages the decoded-picture buffer, and schedules output. [Parser](vvc_parser/) · [Coded bitstream](vvc_cbs/) · [Access units](vvc_access_units/) · [Reference pictures](vvc_dpb_references/) |
| Entropy and coding trees | CABAC readers update arithmetic and probability state. The coding-tree walker splits each region, decodes its coding and transform units, and recovers palette predictor entries and escape samples. [CABAC](vvc_cabac/) · [Residual coefficients](vvc_cabac_residual/) · [Coding trees](VVC_CTU_COVERAGE.md) · [Palette](vvc_palette/) |
| Prediction and reconstruction | Intra prediction constructs reference edges, selects a predictor and filters the resulting samples. Inter prediction binds motion vectors to reference frames and chooses compensation, resampling, optical flow or combined intra/inter prediction. Reconstruction adds transform residuals and updates the IBC buffer. [Intra prediction](vvc_intra_predict/) · [Motion vectors](vvc_mvs/) · [Inter prediction](vvc_inter_predict/) · [Transforms](vvc_intra_transform/) · [Reconstruction](vvc_reconstruct/) |
| Filters and frame dependencies | Workers publish per-row readiness for reconstruction, luma mapping, deblocking, SAO and ALF. Resampled references can require a different source row from the destination block’s row. [Task scheduler](vvc_threads/README.md) · [Resampled reference rows](vvc_reference_rows/) · [Adaptive loop filtering](vvc_alf_control/) |

## Reproduce a decoder run

From the repository root, prepare the compiler and pinned archive. Set `ARCHIVE` to the archive path and `SAMPLES` to the absolute FATE sample directory. The focused builder creates two executables in a scratch directory. Both include the native fixes listed in `providers.json`. The `checked` build adds the Surface providers. Passing `--samples` runs `fate-vvc` on both builds. [Source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
work=$(mktemp -d)
python3 ports/ffmpeg/h26x/qualify_vvc.py build "$work" --archive "$ARCHIVE" --cc clang --samples "$SAMPLES"
python3 ports/ffmpeg/h26x/qualify_vvc.py imports "$work"
```

Profile a file and an Annex B pipe with the same four-worker decoder. The uninstrumented checked program, its instrumented copy and the specified native reference must emit identical frame checksums.

```sh
python3 ports/ffmpeg/h26x/audit_decode.py --codec vvc --threads 4 \
  --build "$work/checked" --reference "$work/native/ffmpeg" \
  --caller-map "$work/imports.json" --out "$work/profile" \
  --sample "$SAMPLES/vvc-conformance/IBC_B_Tencent_2.bit" \
  --sample "$SAMPLES/vvc-conformance/10b422_L_5.bit" \
  --pipe "$SAMPLES/vvc-conformance/RPR_A_4.bit"
```

`run.json` records the instrumented C objects and decoded frame counts. `executed-functions.tsv` names the native source functions and adapters that actually ran. `coverage.lcov` locates their branches. Compare these observations with `compiled-functions.tsv` to locate functions the corpus did not reach. Immutable normative tables do not produce function counters.

## What the controls measure

- The upstream `fate-vvc` group compares complete picture outputs. The CBS round trips check wire bytes and decoded pictures after an access-unit delimiter rewrite. Private callback tests reach motion, edge, lifecycle and failure states that need a particular decoded history. [CBS checks](tests/vvc_conformance.py) · [Worker lifecycle](vvc_threads/) · [Motion and reference scaling](vvc_resampling/)
- A four-worker M5 audit of the 99-option build matched the original FFmpeg program on 207 frame observations across nine files and two Annex B pipe runs. LLVM instrumented 61 C objects. Of 10,756 compiled function records, 1,880 ran. The strict import check found 533 checked roots across 51 original objects. Stock and checked each passed all 32 upstream FATE targets. For original C source under `libavcodec/vvc`, 34 lines in seven translation units had a positive branch counter, primarily checked-call assertions, reference result handling and sample-depth/DSP table installation. Included adapters and external libraries have their own boundaries. The sample includes all-intra palette, IBC, 4:2:2, ALF, LMCS, RPR, weighted prediction and wavefront processing.
- Five additional ITU palette streams cover random-access, all-intra and low-delay pictures. Standalone M5 and Xeon decoders matched 498 published component-plane hashes and all five whole-stream YUV hashes over 166 pictures. The callback test separately matched 148,100 CABAC query records and the complete output state of 385 valid and refused cases. [VVC conformance specification, §6.6.5.3](https://www.itu.int/epublications/publication/itu-t-h-266-1-v3-2026-01-conformance-specification-for-itu-t-h-266-versatile-video-coding)

The pinned software decoder supports single-layer 8-, 10- and 12-bit pictures. Two official multilayer samples and a 16-bit picture stream need capabilities beyond that native decoder. Successful parsing or remuxing of these inputs establishes bitstream handling only. [Reference-picture and resampling controls](vvc_resampling/)
