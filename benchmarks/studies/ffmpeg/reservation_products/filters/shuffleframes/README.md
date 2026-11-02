# Registered ShuffleFrames groups

The client feeds FFmpeg's registered video filter with four mappings. They swap two YUV frames, duplicate and drop YUV or RGB frames, or reverse a sixteen-frame RGB group. The group clock includes source submission, clone and transfer work, and output draining. It records thread CPU and wall time independently. The ownership client records every returned frame's original owner tag, timestamp, full raster and disposal event.

```sh
./benchmarks/bench study ffmpeg-port-shuffleframes
./benchmarks/bench study ffmpeg-port-shuffleframes-guest -- --case official-thread-yuv-duplicate-drop
./benchmarks/bench study ffmpeg-port-shuffleframes-ownership -- --origin git --all
```

Prepare `shuffleframes` with `reservation_products/prepare.py build` and set `VIVE_FFMPEG_CACHE` to its product cache. Use `--job` to select a mapping and release origin for elapsed measurements. The default ownership run checks a successful duplicate/drop graph, a failed clone and a failed submission. The full run has 165 recorded graphs per arm. Each arm has its own expected history.

Two Linux windows timed 512 source-built processes across both release origins and all four source stages. The reserved candidate took 1.013–1.044 times the stock group thread clock. All 32 four-group instruction measurements matched their full output. The eight source-built release/arm combinations also reproduced all 1,320 original ownership traces. A separate replay timed 512 original programs on the same mapping and group counts. The per-round clocks, ratios, counts and ownership receipts are in `qualified-linux.json.gz`.
