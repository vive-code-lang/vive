# Windows Media Audio Lossless decoder

The Surface decoder reads ASF packet fragments, reconstructs the frame bitstream, decodes independently tiled channels, and restores 16-bit or 24-bit PCM. Its adapter uses FFmpeg’s AVFrame allocator, channel layouts, error codes, diagnostics and callback ABI. WMA formats share the frame-length calculation in [frame_size.vive](../wma/frame_size.vive).

[packet.vive](packet.vive) and [reservoir.vive](reservoir.vive) handle sequence breaks, bit-aligned fragments, drain and flush. [frame.vive](frame.vive) and [tile.vive](tile.vive) schedule frame allocation, channel groups and trim counts. [syntax.vive](syntax.vive) reads filter metadata, adaptive residues and raw tiles. [predict.vive](predict.vive) restores PCM from the adaptive filters and retains their history across tiles.

The port follows FFmpeg 8.1.1’s supported decoder features. That decoder rejects arithmetic-coded tiles. It reads a signaled inverse-LPC header and reports that the inverse filter is unimplemented.

With a configured stock build and the FFmpeg FATE sample directory, run these from the repository root.

```sh
python3 ports/ffmpeg/wmalossless/check.py "$stock" "$candidate" "$samples"
python3 ports/ffmpeg/wmalossless/api.py "$stock" "$candidate" "$samples" "$scratch/api"
python3 ports/ffmpeg/wmalossless/dsp_check.py "$stock" "$candidate" "$scratch/predictors"
```

The first command relinks the actual decoder and checks its PCM against stock and four upstream FATE references. The API comparison exercises packet damage, flush, invalid stream configuration, retained frames and both packet framing modes. The predictor comparison also checks adaptive coefficients and history on data outside the recordings.

The decoder derives from FFmpeg’s `libavcodec/wmalosslessdec.c`, © 2007 Baptiste Coudurier, Benjamin Larsson and Ulion, © 2008–2011 Sascha Sommer and Benjamin Larsson, © 2011 Andreas Öman, and © 2011–2012 Mashiat Sarker Shakkhar. It uses LGPL-2.1-or-later.
