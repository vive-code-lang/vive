# RealAudio 1.0

FFmpeg registers this encoder and decoder as `real_144`. A 20-byte packet
represents four 40-sample speech blocks. Both directions use the same
[fixed-point speech model](model.vive), [excitation codebooks](tables.vive)
and [CELP synthesis](synthesis.vive). The state retains the previous LPC
filter, energy, adaptive codebook, and ten samples of output history.

The [decoder](decoder/decoder.vive) reads reflection, gain and excitation
indices and writes signed 16-bit PCM. The [encoder](encoder/frame.vive)
looks ahead into the next frame to fit LPC coefficients, searches the adaptive
and fixed codebooks, and writes the selected indices. Its checked timestamp
queue accounts for the one-frame delay and the shorter final frame.
The native adapters borrow FFmpeg’s frame and packet buffers.

Run from `ports/ffmpeg` with the pinned FFmpeg 8.1.1 source archive and
FATE sample directory.

```sh
python3 -m realaudio.ra144.build stock --out /tmp/ra144 --archive "$FFMPEG_ARCHIVE"
python3 -m realaudio.ra144.build vive --out /tmp/ra144 --archive "$FFMPEG_ARCHIVE"
python3 -m realaudio.ra144.check --stock /tmp/ra144/stock --candidate /tmp/ra144/vive \
  --samples "$FATE_SAMPLES" --out /tmp/ra144/recordings
python3 -m realaudio.ra144.decoder.check --stock /tmp/ra144/stock --candidate /tmp/ra144/vive \
  --out /tmp/ra144/decoder
python3 -m realaudio.ra144.encoder.check --stock /tmp/ra144/stock --candidate /tmp/ra144/vive \
  --out /tmp/ra144/encoder
python3 -m realaudio.ra144.model_check --stock /tmp/ra144/stock
python3 -m realaudio.ra144.encoder.search_check --stock /tmp/ra144/stock
```

The recording check runs the upstream decode and encode FATE targets and
compares two complete recordings through decode, encode into RealMedia, and
decode again. The API checks cover malformed packet sizes, multi-frame packets,
allocation errors, timestamps, held objects, and drain. The model oracle
compares the checked filter state with FFmpeg’s original integer routines.
The search oracle compares codebook choices at near ties under each rounding mode.
