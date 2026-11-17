# Robust MPEG audio over RTP

The `mpa-robust` receiver produces MP3 audio data units (ADUs) from RTP payloads. The registered FFmpeg handler calls `vive_mpa_rtp_parse` for incoming datagrams and for subsequent ADUs from an aggregate. Its close callback calls `vive_mpa_rtp_close`. FFmpeg builds the translation unit when `CONFIG_RTPDEC` is enabled. The MPEG provider selects Surface with `CONFIG_LIBVIVE_MPAUDIO`. [RFC 5219](https://www.rfc-editor.org/rfc/rfc5219.html) · [FFmpeg receiver](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpdec_mpa_robust.c)

Surface reads the 6-bit and 14-bit length descriptors, emits complete ADUs, and keeps the remainder of an aggregate for replay. A new first fragment replaces the unfinished one. Continuations check the declared ADU size and timestamp before appending. When a continuation overruns the declared size, the receiver publishes every byte accumulated by FFmpeg. The C adapter connects these decisions to the private payload state, AVPacket, dynamic AVIO buffer and logger. [Surface receiver](payload.vive) · [FFmpeg adapter](adapter.h)

Run the standalone archive build from the repository root. It also writes the FFmpeg headers.

```sh
python3 ports/ffmpeg/mpaudio/rtp/build.py --out /tmp/mpa-rtp
```

The qualification needs a configured FFmpeg n8.1.1 stock build with `ffprobe_g`, SDP, RTP, and the fixed and float ADU decoders. Supply the seven `mpeg*.mp3` recordings from the MPEG audio registered sample set.

```sh
python3 ports/ffmpeg/mpaudio/rtp/check.py --stock /path/to/ffmpeg-build \
  --samples /path/to/mpaudio-registered/samples --work /tmp/mpa-rtp-check
```

The direct comparison resolves the actual protocol handler by name and checks packet bytes, timestamp, private split and fragment state, ordered FFmpeg calls, and log text and level. It exercises every descriptor size, fresh and replay failures, and six allocation failures across packet creation, split storage, fragment opening, writing and completion. The public comparison links the uninstrumented receiver translation unit and verifies its two Surface imports. It feeds SDP and RTP through `avformat_open_input` and `av_read_frame`, compares each ADU against its source, and compares PCM from both decoders. The default parser receives ADUs with MPEG sync bits. Parser-disabled sessions pass ADUs with those bits cleared. [Two-host results](results.json)
