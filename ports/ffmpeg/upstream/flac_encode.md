# Checked FLAC encoding in FFmpeg

The opt-in n8.1.1 build runs Vive inside FFmpeg's registered FLAC encoder for all 1–8 channel layouts at its negotiated depths of 16, 24 and 32 bits. Vive chooses constant, verbatim or fixed-prediction subframes, writes both CRCs, and returns the PCM and packet byte counts. FFmpeg’s automatic stereo setting lets Vive choose independent or left/side coding. Explicit independent, left/side, right/side and mid/side settings select the corresponding checked assignment. For other channel counts, FFmpeg uses independent channels even when a stereo option was supplied. [Checked frame encoder](../flac_encode.vive) · [Bit writer](../../../core/std/bit_writer.vive)

FFmpeg registers packed S16 and S32 input. S16 input encodes at 16 bits, including when the caller requests 8. S32 input encodes at 24 bits unless the caller requests greater precision and enables experimental compliance, which selects 32 bits. The standalone checked frame entry also accepts packed 8-bit samples. For 24 bits the adapter uses a checked PCM map to drop the low byte of each S32 lane into FFmpeg's existing MD5 scratch. Matching little-endian S16 and S32 use the input directly. FFmpeg owns the AVFrames and AVPackets, updates STREAMINFO from the accepted PCM, timestamps output, muxes and flushes. [Pinned FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacenc.c) · [PCM maps](../pcm/linear.vive)

Any explicit compression level, including `-compression_level 5`, uses stock FFmpeg. Non-default predictor, Rice partition, LPC precision and quantization options also select stock. The adapter checks the borrowed sample extent and both returned counts against the host buffers. A failed callback returns an error before publishing a packet. Seekable output receives final sample totals and MD5. Live output uses FFmpeg's unknown-total header. [Registered adapter](flac_encode_adapter.h)

## Reproduce

Build Core's `nativeC`, fetch the pinned FFmpeg archive, and install Python SoundFile with a FLAC-capable libsndfile. Set `FATE_SAMPLES` to the official audio sample tree and `XIPH_FLAC` to a Xiph `flac` executable. The wide run used Xiph 1.5.0. [Reference builder](../reference.py) · [FATE samples](flac.md)

```sh
python3 ports/ffmpeg/upstream/flac_encode_build.py
python3 ports/ffmpeg/upstream/flac_encode_check.py --samples "$FATE_SAMPLES" --sanitize \
  --xiph "$XIPH_FLAC" --report .research-cache/ffmpeg/flac-wide-encoder-callback/check.json
```

The build defaults to `.research-cache/ffmpeg/flac-wide-encoder-callback/`. Use `--out` for a separate build, `--vive-root` to select a source checkout and `--native-c` to select the compiler. Omitting `--samples` runs the three self-contained FATE targets.

## Registered results

Stock and checked builds each passed 13 official FATE targets. In 39 additional configurations, both encoders produced 115 packets each. The pinned stock AVCodec decoder reproduced every sample when given the encoder's packet boundaries. Xiph decoded seekable and live streams from both encoders byte-for-byte. The public client checked packet PTS and duration, final sample totals, STREAMINFO frame sizes and the MD5 of the packed PCM. It forced one callback refusal per configuration and checked the assignment bits in emitted stereo frame headers. Eleven explicit compression or predictor configurations retained byte-identical stock output with the refusing replacement linked. [Registered results](../results/flac-encode/registered-precision.json)

At the maximum block size, the stock and checked encoders each produced two packets for 65,536 samples of noisy 32-bit audio, both in eight-channel independent and stereo mid/side configurations. Pinned stock's raw FLAC parser reported zero packets on all four files. Its AVCodec decoder and Xiph decoded all four correctly. On the stock eight-channel file, a diagnostic build observed the parser's sparse-header check with one header in 212,950 buffered bytes. [Pinned FLAC parser](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flac_parser.c#L772-L779) · [Registered results](../results/flac-encode/registered-precision.json)

At 24 bits and eight channels, forced refusal and six invalid return-count cases each produced zero packets and left the allocated packet payload and guards untouched. The short input owner, one-byte output capacity, host packet denial and MD5 scratch allocation denial also exercised refusal. ASan and UBSan covered the encoder, checked exports and public client, including 32-bit left/side, right/side and mid/side. Both big- and little-endian input packers ran on little-endian Apple arm64. A native big-endian FFmpeg process remains untested. [Registered results](../results/flac-encode/registered-precision.json) · [Independent checked frame results](../results/flac-encode/standalone-frames-precision.json)

## Earlier PCM16 results

The earlier registered PCM16 build at `c9dd996663799e97a09eec5ce938ba0c182aa668` passed the same 13 FATE targets. Twelve controls, including PCM24 and three-channel input, used stock in that build. Eight comparisons covered one-sample streams and final blocks, frame numbers above 127, a nonstandard sample rate, constants, ramps, noise and correlated stereo. Empty input produced zero audio packets in both encoders.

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

The encoder builder accepts `--library` for an explicitly prepared provider archive. Use the matching compiler and source checkout when rebuilding that archive; the decoder and encoder qualifications are separate.
