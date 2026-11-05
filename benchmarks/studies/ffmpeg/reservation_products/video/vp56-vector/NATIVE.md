# VP56 golden-reference neighbor scan on M5

The registered predictor scans up to twelve previously decoded neighbors and returns two motion vectors, their rank and the prediction context. The native cases replay 64 previous-reference calls and 64 golden-reference calls. Only the golden-reference M5/Rust comparison crossed the slowdown screen. Selected/Rust was 1.05953 [1.04592, 1.07266] and 1.05171 [1.02465, 1.06261] in the two timing seeds. The two checked M5 objects were byte-identical. [Captured cases and controls](../../../../../cases/ports/ffmpeg/video/video_vp56_predictor)

Functional AArch64 execution on the same linked libraries reproduced the complete vectors, rank and context for all 128 calls in each arm. The golden checked call averaged 480.047 instructions, versus Rust's 438.891. Both averaged 38.406 caller-buffer reads and four writes. Before the first caller-buffer read, checked executed 107 instructions and Rust executed 109. After that read the averages were 373.047 and 329.891. [Per-PC counts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp56-vector-native-isa.json.gz) · [Observer](../native_arm64.py)

The checked neighbor loop moves its carried state through two register pairs. Relative to the checked export, `+0x308 mov x21,x14` and `+0x30c mov x19,x22` each executed 607 times. The corresponding `+0x394 mov x14,x21` and `+0x398 mov x22,x19` each executed 527 times. Together these four instructions ran 2,268 times across the 64 golden calls. The total checked/Rust instruction difference was 2,634. This localizes a candidate experiment in loop-carried state assignment. It does not establish how many of the four moves can be eliminated or how much time that would save.

The six genuine resident VP6-family film comparisons put selected/stock at 0.991–1.018. Keep their full decoded-pixel, held-frame and dispatch observations when changing the predictor. Recheck both native reference modes and the two M5 golden timing seeds. [Registered film study](README.md)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/video/native_arm64.py vp56 --native "$M5_BUILD/native/video_vp56_predictor" --input benchmarks/cases/ports/ffmpeg/video/video_vp56_predictor/vp56-vectors.tsv --output vp56-counts.json
```

The golden-reference M5/Rust comparison is tracked in [issue #234](https://github.com/vive-code-lang/vive/issues/234). [ISA receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp56-vector-native-isa.json.gz)
