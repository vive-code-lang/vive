# Codec measurements

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../core/runtime/README.md)

The G.711 comparison links the same C driver to stock FFmpeg 8.1.1 and a build that calls the checked Vive codec. Each row reports the median paired **Vive time divided by stock time** on an Apple M5 Max. Lower is faster. Each implementation processes the same non-silent samples with one codec thread; packet creation and frame handling follow the same `AVCodec` API. The table-backed executable was 33,264 bytes larger than the stock FFmpeg executable. [Driver](../codec_bench.c) · [Protocol](../codec_bench.py)

| Samples per packet | Operation | Arithmetic Vive | Checked tables | Tables and checked maps |
|---:|---|---:|---:|---:|
| 160 | μ-law encode | 2.38× | 1.33× | 0.980× |
| 160 | A-law encode | 2.48× | 1.33× | 0.971× |
| 160 | μ-law decode | 1.27× | 1.12× | 0.978× |
| 160 | A-law decode | 1.37× | 1.11× | 0.968× |
| 4,096 | μ-law encode | 7.39× | 2.32× | 0.989× |
| 4,096 | A-law encode | 7.46× | 2.30× | 0.992× |
| 4,096 | μ-law decode | 2.73× | 1.26× | 1.000× |
| 4,096 | A-law decode | 3.15× | 1.27× | 1.017× |

All three cohorts used 16 balanced stock/Vive blocks per case and the same stock harness binary. Each candidate matched the stock output before timing. The measured compiler emitted a separate C map loop with one preflight; the current compiler instead lowers the checked source body. At 4,096 samples every mapped interquartile range included 1.0, and the mapped FFmpeg executable was 33,248 bytes larger than stock. The raw directories include sample quartiles, throughput, code size, corpus and timing definitions. [Arithmetic](mac-codec-original/) · [Checked tables](mac-codec-tabulated/) · [Checked maps](mac-codec-map/)

The process tests start a fresh program and include file I/O, startup, parsing, codec work, muxing and teardown. They compare both the narrower standalone command and the substituted upstream executable to their respective stock builds. A full-command ratio measures a different boundary from the table above. [Arithmetic standalone](mac-process-standalone/) · [Arithmetic upstream](mac-process-substituted/) · [Tabulated standalone](mac-process-table-standalone/) · [Tabulated upstream](mac-process-table-substituted/)
