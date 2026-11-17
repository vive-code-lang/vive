# Original Sound Quality

The OSQ demuxer reads a 48-byte stream descriptor and finds the compressed
data in a RIFF/WAVE envelope. The decoder buffers incoming packet fragments
until it can reconstruct a block. A block selects a predictor and a residual
coding mode for each channel. The decoder carries five samples of history
across blocks and converts that history when stereo decorrelation changes.

- `format.vive` implements the probe, RIFF traversal and stream metadata.
- `decoder.vive` handles configuration, packet buffering, draining and flushing.
- `block.vive` reads the little-endian bitstream and writes the output planes.
- `prediction.vive` implements all 15 predictors and the adaptive Rice parameter.
  The adaptive sum covers the last three magnitudes, while the divisor counts
  every sample in the current block.

The C adapters bind those procedures to FFmpeg's AVIO, packet, layout and
frame APIs. OSQ delegates packet reads to the shared raw demuxer. The combined
build enables the checked `raw-demux` provider for that operation.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m osq.build stock --out /tmp/osq-pair --archive "$FFMPEG_ARCHIVE"
python3 -m osq.build vive  --out /tmp/osq-pair --archive "$FFMPEG_ARCHIVE"
python3 -m osq.check --out /tmp/osq-pair --samples "$FATE_SAMPLES" --report /tmp/osq.json
```

The check runs the upstream OSQ FATE target, compares packet metadata and
decoded PCM for independent mono and stereo streams at 8, 16, 20 and 24 bits,
and tests adaptive Rice against the original FFmpeg implementation.
