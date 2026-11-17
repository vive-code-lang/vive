# True Audio

The `tta` package installs four checked FFmpeg 8.1.1 registrations. The encoder and decoder use the same eight-tap adaptive filter and Rice parameter updates. The decoder reads ordinary and password-protected TTA1 packets. The raw demuxer reads and verifies the seek table, returns timestamped packets and seeks to frame boundaries. The muxer holds packets until it can write their sizes and the final sample count. [Codec arithmetic](filter.vive) · [Decoder](decoder/open.vive) · [Encoder](encoder/open.vive) · [Demuxer](format/read.vive) · [Muxer](mux/write.vive)

The C adapters supply FFmpeg-owned frames and packets, AVIO, AVOptions, timestamps and allocation services. Surface controls allocation order and cleanup on refusal. Decoding 24-bit audio uses the destination frame as the word buffer. Smaller samples narrow from scratch only after a complete packet decodes. [Decoder frame lifecycle](decoder/frames.vive) · [Sample output](decoder/predict.vive) · [Encoder frame lifecycle](encoder/frames.vive)

## Run the comparisons

Build the matching stock and checked binaries with the combined builder. Pass the official FATE samples directory to include both password-protected and ordinary recordings. The checker compares compressed files and pipes, decoded PCM, packet tables, seeks and malformed input. It also checks which procedures the four original registration objects reference. [Build module](build.py) · [Combined FFmpeg builder](../upstream/media_build.py)

```sh
python3 ports/ffmpeg/tta/check.py --stock "$BUILD/stock" --checked "$BUILD/vive" \
  --samples "$FATE_SAMPLES" --report "$BUILD/tta-check.json"
make -C "$BUILD/vive" SAMPLES="$FATE_SAMPLES" \
  fate-acodec-tta fate-lossless-tta fate-lossless-tta-encrypted
```

For a very short packet FFmpeg may reserve enough space for the Rice data but too little for the four-byte CRC. It can report success with an invalid checksum. The checked writer releases that reservation and retries with a larger packet. The short-packet check compares the Rice payload and the CRC and decodes the result through the stock strict decoder.

The source and existing public ABI examples derive from the project's retained True Audio work at `a8a2e0dd3acf11e9aec66296d569c1103a82d1f4`. The code uses FFmpeg's LGPL 2.1-or-later terms. [Pinned FFmpeg TTA decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/tta.c) · [Notices](../upstream/licenses)
