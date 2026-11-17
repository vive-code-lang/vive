# VVC decoder tables

FFmpeg's VVC decoder and its assembly workers read these 22 arrays from the original read-only symbols in `libavcodec/vvc/data.o`. The Surface package generates their contents on the build machine. Target code uses the same array types, dimensions and addresses throughout decoding.

[generate.vive](generate.vive) shares the diagonal scan with the residual decoder. It constructs DCT-VIII and DST-VII from 60 integer coefficients, reflects interpolation phases, and expands scaling defaults, motion-refinement weights and transform-mode ranges. [nonseparable.vive](nonseparable.vive) holds the low-frequency nonseparable transform matrices. [alf.vive](alf.vive) holds the fixed adaptive loop filter coefficients and their class mappings.

The registered `vvc-tables` build uses `HOSTCC` to run the checked generators and gives the resulting static initializers to FFmpeg's target compiler. To generate just the headers from the repository root, run:

```sh
PYTHONPATH=ports/ffmpeg python3 ports/ffmpeg/h26x/vvc_tables/build.py /tmp/vvc-tables
```

To compare two configured builds and run their upstream VVC decoded-frame checks, supply the stock build, the checked build and the FATE sample directory:

```sh
python3 ports/ffmpeg/h26x/vvc_tables/check.py STOCK_BUILD CHECKED_BUILD FATE_SAMPLES
```

The comparison reads every linked array through FFmpeg's public table declaration, including unused scan padding. It also verifies the exported symbol sizes and read-only storage.
