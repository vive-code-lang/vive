# Filter graph configuration draft

This is a partial port of FFmpeg 8.1.1's `libavfilter/avfiltergraph.c`. The four Surface modules contain draft implementations of callback configuration arrays, format validation, a round of graph negotiation, converter selection and insertion, configuration of links and sinks, and the order of graph configuration phases. The adapters access FFmpeg links, merger callbacks and graph storage. The ordinary product continues to use its existing graph driver.

The three workers share five host accessors declared with `pub extern c` in [access.vive](access.vive). Each export grants host trust to its own module and to `access.vive`. Omitting the latter grant rejects `gd_query_filter` at the call to `vgd_pad_count`. Build the native archive from the repository root after building `nativeC` in `core/`.

```sh
PYTHONPATH=ports/ffmpeg python3 -c 'from pathlib import Path; from avfilter.graph_driver.build import library; library(Path("/tmp/vive-graph-driver"), Path("core/.lake/build/bin/nativeC").resolve(), "clang", Path("core/runtime").resolve())'
```

On November 17, 2026, a temporary FFmpeg 8.1.1 build redirected `filter_query_formats`, `query_formats`, and `avfilter_graph_config` to the three Surface workers. The rebuilt `avfiltergraph.o` imported all three exports. On Apple M5 Max and Intel Xeon Platinum 8573C, the relinked executable matched stock on the [public graph cases](../graph_formats/check.py), including ten three-packet audio and video streams and two refusals with automatic conversion disabled. Both comparisons exited 0.

A release patch, provider registration, and tests for delayed queries, missing converters, filter-thread allocation and sink configuration are still needed. Upstream C handles the graph lifecycle, format scoring and final selection, command queue, sink heap and scheduler. The adjacent [graph-formats provider](../graph_formats/README.md) covers common configuration setters in `formats.c`.
