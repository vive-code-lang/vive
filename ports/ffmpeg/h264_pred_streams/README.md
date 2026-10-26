# H.264 partial-neighbor intra fixtures

These four independently decodable, three-frame IDR groups exercise FFmpeg's H.264 macroblock-adaptive frame/field (MBAFF) chroma DC callbacks. The inputs are synthetic patterns with constrained intra prediction. The standard decoder supplies the available-neighbor modes. The checked build matched every decoded pixel against FFmpeg 8.1.1.

| File | Reported H.264 profile | Checked partial-left callbacks |
| --- | --- | --- |
| mbaff420-top.h264 | Main, 8-bit 4:2:0 | left0_top ×4, left1_top ×8 |
| mbaff420-left.h264 | High, 8-bit 4:2:0 | left0 ×8, left1 ×12 |
| mbaff422-lower.h264 | High 4:2:2, 10-bit | left1_top ×8, left1 ×8 |
| mbaff422-upper.h264 | High 4:2:2, 10-bit | left0_top ×4, left0 ×4 |

The source is 160×128 planar video at a nominal input rate of 20 Hz. FFmpeg 7.1 from imageio-ffmpeg encoded the source using libx264. Encoder settings and the specific three-frame groups appear in [generate.py](generate.py). To produce an independent copy, run `python3 generate.py --encoder /path/to/ffmpeg --out /tmp/h264-pred-streams`. Running the same encoder reproduced all four files byte for byte. Decoding the retained inputs only requires the pinned FFmpeg 8.1.1 stock and checked binaries.

During fixture selection, the stock decoder rejected 16 of 144 three-frame candidates for unavailable intra reference blocks. The retained groups were admitted by strict stock decoding independently, including flush. No rejected group contributes to the output or coverage totals.
