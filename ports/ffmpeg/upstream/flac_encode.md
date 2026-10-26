# Checked PCM16 FLAC encoding in FFmpeg

The opt-in n8.1.1 build runs Vive inside the registered FFmpeg FLAC encoder for packed 16-bit mono or stereo PCM under the default compression settings. Vive selects constant, verbatim or order 0–4 fixed prediction with Rice residuals, compares independent stereo and left/side coding, and emits the complete frame and both CRCs. The frame result contains two independent 64-bit counts for consumed PCM and produced encoded bytes. [Checked frame encoder](../flac_encode.vive) · [Reusable MSB-first bit writer](../../../core/std/bit_writer.vive)

FFmpeg selects the block size, owns AVFrames and AVPackets, timestamps the packets, updates STREAMINFO and the PCM MD5, and handles muxing and flushing. The callback checks both counts against the actual PCM extent and packet capacity before publishing a packet. An encoder refusal returns an error. Seekable output gets final sample totals and MD5. A live FLAC pipe carries the ordinary unknown-total header. [Pinned FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacenc.c)

The checked path supports explicit block sizes and sample rates accepted by upstream. Any explicit compression level selects stock FFmpeg, including `-compression_level 5`. A private encoder option that differs from its declared default also selects stock. This includes predictor type or search, Rice partition limits and exact parameters, multidimensional quantization, LPC coefficient precision, and forced stereo decorrelation. Wider PCM, channel counts above two and big-endian hosts use stock. A plain build without `--enable-libvive-flac-encode` uses the upstream encoder.

## Reproduce

Build Core's `nativeC`, fetch the pinned FFmpeg archive with the [reference builder](../reference.py), and install Python SoundFile with a FLAC-capable libsndfile. From the Vive root:

```sh
python3 ports/ffmpeg/upstream/flac_encode_build.py
python3 ports/ffmpeg/upstream/flac_encode_check.py --samples "$FATE_SAMPLES" --sanitize --profile
```

The initial registered benchmark used codec source `c9dd996663799e97a09eec5ce938ba0c182aa668`. A fresh archive reproduced the 46,374-byte generated C linked for timing. A separate build from the final patch produced identical FFmpeg encoder and checked object files and passed the same checks.

The output defaults to `.research-cache/ffmpeg/vive-flac-encode/`. `--out` selects an independent directory. `--vive-root` selects the codec sources and runtime and `--native-c` selects the compiler. The FATE tree needs the same four files listed in the [decoder notes](flac.md). Without `--samples`, the runner executes the three self-contained codec and seek targets.

## Compatibility and errors

Stock and checked builds each passed 13 official FATE targets. A probe at the registered callback confirms the default FATE Rice corpus reaches Vive. Twelve advanced-option, PCM24 and three-channel controls produced byte-identical stock FLAC even when the test substitute refused all calls. Eight stream comparisons covered inputs down to one sample, a one-sample terminal block, frame numbers above 127, a nonstandard sample rate, constant PCM, ramps, noisy audio and correlated stereo. Empty input additionally produced zero audio packets in both encoders.

Pinned stock FFmpeg and independent libsndfile 1.2.2 decoded every output, including seekable and live streams, to the exact original PCM samples. A public AVCodec client checked PTS and duration for every packet, verified the final flush timestamp and STREAMINFO, and used padded packet buffers to check writes stayed within the host allocation. A separately linked real encoder rejected refusal, truncated or full-width wrong PCM counts, and zero, undersized or excessive encoded lengths. A denied host packet allocation returned ENOMEM, and every rejection published zero packets. ASan/UBSan covered the registered FFmpeg encoder, the checked export and the public client on four full/short-frame cases. [Native AVCodec and FATE results](../results/flac-encode/upstream.json) · [Checked frame vectors and refusal checks](../results/flac-encode/frames.json)

## Selected frame planner

The current planner uses lower and upper encoded-size bounds to avoid exact Rice sizing when those bounds already determine which stereo form wins. A separate 16-pair comparison on Apple M5 Max measured 0.825× and 0.941× stock wall time for mono/stereo at 256 samples, and 0.980× and 1.043× at 4,096. The selected and original encoders emitted byte-identical frames for the measured inputs. The selected registered build repeated all 13 FATE targets per binary, the fallback/refusal/sanitizer suite, and 32 file/pipe decodes using Xiph's reference `flac` executable. [Planner and method](../results/flac-encode/planner.md) · [Paired observations](../results/flac-encode/planner.json) · [Selected interoperability checks](../results/flac-encode/upstream-selected.json)

## Initial encoder compression and timing

The initial registered benchmark used 12 paired observations per case on an Apple M5 Max. Each observation warmed its persistent encoder with eight input frames, then measured 131,072 samples per channel through `avcodec_send_frame` and `avcodec_receive_packet`. Both encoders used normal FFmpeg packet allocation. Stock used its usual size prediction and Vive requested FFmpeg's verbatim upper bound before shrinking the output to its checked length. Input construction, process startup and final STREAMINFO flushing were outside the interval. Wall time uses `CLOCK_MONOTONIC` and process CPU cycles use macOS `proc_pid_rusage`.

| Channels | Samples per frame | Vive/stock time | Paired IQR | Vive/stock CPU cycles | Vive/stock payload |
|---:|---:|---:|---:|---:|---:|
| 1 | 256 | 0.905× | 0.901–0.915× | 0.901× | 0.980× |
| 2 | 256 | 1.073× | 1.058–1.092× | 1.067× | 0.940× |
| 1 | 4,096 | 1.047× | 1.038–1.054× | 1.051× | 0.985× |
| 2 | 4,096 | 1.172× | 1.155–1.183× | 1.162× | 0.967× |

The timing corpus contains deterministic PCM with small random perturbations and correlated stereo channels. On additional 32,768-sample streams, Vive emitted 91,892 payload bytes for correlated stereo versus stock's 95,047, and 131,168 versus 133,721 for stereo noise. For a mono ramp, Vive emitted 36,174 bytes versus stock's 32,244. Payload excludes container padding and metadata. [Raw times, CPU cycles, packet sizes and corpus definitions](../results/flac-encode/upstream.json)

## Notices

`flac_encode.patch` retains context from FFmpeg's FLAC encoder, copyright 2006 Justin Ruggles, and the configure script, copyright 2000–2002 Fabrice Bellard, 2005–2008 Diego Biurrun and 2005–2008 Mans Rullgard. The encoder is LGPL 2.1 or later. The configure script retains its upstream terms. The opt-in FFmpeg build uses its version 3 licensing option. Vive's checked code and adapter use the [project license](../../../LICENSE). The upstream license texts are retained in [licenses](licenses). [FFmpeg licensing at the source pin](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)
