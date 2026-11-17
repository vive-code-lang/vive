# Filter graph configuration draft

This is a partial port of FFmpeg 8.1.1's `libavfilter/avfiltergraph.c`. The four Surface modules contain draft implementations of callback configuration arrays, format validation, a round of graph negotiation, converter selection and insertion, configuration of links and sinks, and the order of graph configuration phases. The adapters access FFmpeg links, merger callbacks and graph storage. The ordinary product continues to use its existing graph driver.

The first native export exited 1 at `callbacks.vive:15` because the imported host procedure `pad_count` is private to `access.vive`. The remaining roots, C adapters, and a configured binary have not been qualified. The next step is to expose the shared accessors through ordinary Surface functions and rerun the native export from the repository root:

```sh
PYTHONPATH=ports/ffmpeg python3 -c 'from pathlib import Path; from avfilter.graph_driver.build import library; library(Path("/tmp/vive-graph-driver"), Path("core/.lake/build/bin/nativeC").resolve(), "clang", Path("core/runtime").resolve())'
```

The graph lifecycle, format scoring and final selection, command queue, sink heap and scheduler remain in their upstream C implementation. Conversion failure diagnostics use FFmpeg print routines. The draft still needs a release patch and provider registration, compatibility with the existing filter-thread allocation path, and stock-versus-selected public graphs on M5 and Xeon. Test delayed queries, automatic converter insertion, disabled or missing converters, and the sink and command paths. The separate qualified graph-formats provider in the adjacent directory covers the common configuration setters in `formats.c`.
