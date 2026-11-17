# MLP and TrueHD decoding

The two FFmpeg decoders share an access-unit grammar. The major sync describes
the presentation. Each substream then supplies restart parameters, prediction
filters, Huffman residuals and reconstruction matrices. Later substreams may add
channels to the samples written by earlier ones. The selected presentation
determines which matrices and output channel assignments apply.

| Module | Responsibility |
| --- | --- |
| `entry.vive`, `stream.vive` | Packet length and parity, substream boundaries, block sequencing, overlap rules, end markers and flushing |
| `presentation.vive`, `restart.vive` | Major-sync configuration, downmix selection, speaker order and restart state |
| `params.vive`, `block.vive` | Filter and matrix changes, signed Huffman offsets, residuals and bypass bits |
| `dsp.vive`, `noise.vive`, `render.vive` | Sample prediction, noise, rematrixing, interleaved PCM and the lossless check |
| `../common/`, `../huffman.vive` | Shared wire headers, checksums, channel masks and Huffman codewords |

`mlp_decode_adapter.h` keeps FFmpeg’s codec registration, AVOptions, frame
allocator, channel layout and side data at their C ABI. The fourth TrueHD
substream signals an Atmos presentation. Like FFmpeg 8.1.1, the decoder renders
the available audio presentation from the first three substreams.

Two FFmpeg DSP choices affect observable output. Its x86 MMX filter writes the
first sample on an empty block while retaining the old filter history. Its x86
SSE4 and AVX2/BMI2 rematrix kernels read complete four-lane groups. After a
layout change, a group can include a weight and sample from the preceding
presentation. The adapter records the enabled behaviors when the decoder opens.
Surface applies them to the stored samples and matrices.

Run the commands below from the Vive repository root. Use the pinned
[FFmpeg source archive and FATE samples](../../upstream/README.md) for both
builds.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m mlp.decoder.build stock --out /tmp/mlp-pair --archive "$FFMPEG_ARCHIVE"
python3 -m mlp.decoder.build vive  --out /tmp/mlp-pair --archive "$FFMPEG_ARCHIVE"
python3 -m mlp.decoder.check --out /tmp/mlp-pair --samples "$FATE_SAMPLES" --report /tmp/mlp-results.json
python3 -m mlp.decoder.dsp_check /tmp/mlp-pair/stock
```

The checker runs five upstream FATE targets, compares decoded PCM and
downmixes, and replays the same valid and damaged packets through both public
codec APIs. It compares frame bytes, channel metadata, decoder diagnostics,
flushes and host-allocation failures. The generated-stream comparison uses
the pinned encoder to exercise supported sample rates and channel arrangements.
Two authored layout changes compare reused decoder state with a freshly opened
decoder. The DSP checker compares reconstructed PCM, FIR/IIR history, matrix
weights, output byte order and the running lossless checksum against stock
libavcodec. On x86 it exercises MMX, SSE4 and native dispatch separately.
