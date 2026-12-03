# Filter graph configuration

The shared library calls [gd_configure](configure.vive) from `avfilter_graph_config`. It validates the connections, negotiates their formats, configures the links and publishes the sink list. Each [negotiation round](query.vive) asks filters for their formats, merges compatible lists, inserts converters and retries delayed links. [Callback setup](callbacks.vive) supports both query APIs, including dynamically allocated pad arrays. The [adapter](graph_driver_host.h) binds the graph, pads, reference-owning lists, merger callbacks and diagnostic output to FFmpeg. The counters are local to each round.

Build the [paired product](../../upstream/media.md#build-and-compare). With `OUT` set to its output directory, run the public graph comparison from the Vive root.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.graph_formats.check "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
```

On M5 Max and Xeon, the registered builds matched across 12 connector states, 336 default queries, ten three-packet graphs and two negotiation refusals. The comparison exercises the graph through its public entry points. A complete fault sweep through allocation and delayed-query paths remains open.
