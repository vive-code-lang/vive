# VP9 decoder

The [packet parser](parser/frame.vive) classifies a packet before decoding. FFmpeg's coded-bitstream API also uses the [VP9 grammar](cbs/header.vive) to read, rewrite and trace fields. It preserves frame references, splits superframes into borrowed packets and writes the size index when assembling them.

| Decoder stage | Surface sources |
| --- | --- |
| Read profile, color, dimensions, quantizers, reference state and tile layout | [frame header](frame/prefix.vive), [segment parameters](frame/parameters.vive), [tile layout](frame/layout.vive) |
| Adapt symbol probabilities from the compressed header and frame counts | [forward updates](forward/header.vive), [backward updates](prob/adapt.vive) |
| Traverse superblock partitions, decode block modes and find motion vectors | [partition walk](blocks/walk.vive), [block modes](modes/common.vive), [motion prediction](motion/candidates.vive) |
| Decode transform coefficients and schedule reconstruction | [coefficient planes](residual/plane.vive), [block dispatch](block_decode/block.vive), [reconstruction](recon/partitions.vive) |
| Reconstruct pixels at 8, 10 and 12 bits | [directional prediction](pixel_dsp/predict.vive), [motion interpolation](pixel_dsp/subpel.vive), [inverse transforms](pixel_dsp/transform.vive) |
| Deblock the reconstructed picture | [edge masks](block_decode/filter.vive), [filter scheduling](loop_filter/edges.vive), [pixel filters](loop_filter/pixels.vive) |

The [Windows submission code](windows/README.md) feeds DXVA2, both D3D11 decoder interfaces and D3D12. The [tile allocator correction](frame/tile-allocation.patch) keeps the previous workers and progress counters together when a resize runs out of memory. The next packet retries the replacement.

FFmpeg lends its frame planes and owns its buffer references, thread primitives and native codec entry points. The combined software decoder installs the checked DSP table for every transform size and interpolation mode. When both checked DSP features are enabled, initialization goes straight to that table.

The [device adapters](device/README.md) submit checked frame state to hardware and compare decoded output through the native driver.

Build the selected providers with the [upstream FFmpeg builder](../upstream/README.md). Compare raw decoded frames and rewritten packet bytes against a stock build, using the same FATE sample root for both. The two corpus checks accept individual filenames for a focused replay. The DSP check compares the registered functions with FFmpeg’s scalar reference, including negative line strides and coefficient-buffer clearing.

```sh
python3 ports/ffmpeg/vp9/check.py --stock /tmp/stock/ffmpeg --vive /tmp/vive/ffmpeg --samples /tmp/fate-suite
python3 ports/ffmpeg/vp9/check_dsp.py /tmp/vive
python3 ports/ffmpeg/vp9/storage/check.py /tmp/vive
python3 ports/ffmpeg/vp9/cbs/check.py --stock /tmp/stock/ffmpeg --vive /tmp/vive/ffmpeg --samples /tmp/fate-suite
```

The decoder and the coded-bitstream grammar derive from FFmpeg under LGPL-2.1-or-later. The upstream source retains its author notices.
