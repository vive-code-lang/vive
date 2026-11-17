# RealAudio Lossless

The RALF decoder accepts the original RealMedia packets through FFmpeg's
`ralf` codec registration and delivers native-endian planar signed 16-bit PCM.
The RealMedia demuxer supplies the packets.

[Decoder](decoder.vive) validates the stream configuration, joins 8,192-byte
packet fragments, and reads the block-size table. [Blocks](blocks.vive)
selects the channel model and reconstructs mono, independent stereo, and
the three joint-stereo encodings. [Channel](channel.vive) decodes raw and
Huffman-coded residuals and applies the linear predictor.

[Lengths](lengths.vive) contains the six format-defined families of Huffman
code lengths. [Books](books.vive) expands them once per process into the
shared two-level decoder tables. A second decoder reuses the same 554,956
entries. This also lets a decoder open under smaller per-allocation limits
than stock FFmpeg, which builds private tables for each codec context.
The registration adapter borrows packets
and frame planes, delegates frame allocation to FFmpeg, and emits its
diagnostics.

From `ports/ffmpeg`, build the pinned FFmpeg 8.1.1 pair and run its public
packet and FATE checks.

```sh
python3 -m ralf.build stock --out /tmp/ralf --archive "$FFMPEG_ARCHIVE"
python3 -m ralf.build vive --out /tmp/ralf --archive "$FFMPEG_ARCHIVE"
python3 -m ralf.check --stock /tmp/ralf/stock --candidate /tmp/ralf/vive \
  --samples "$FATE_SAMPLES" --out /tmp/ralf/public
python3 -m ralf.books_check --stock /tmp/ralf/stock
python3 -m ralf.tests.channel --stock /tmp/ralf/stock
```

The public fixtures author packet codes and their expected PCM independently.
They cover the short and long residual codebooks, predictions, all stereo
modes, split and partial packets, flushes, and frame retention after close.
The two native oracles check the decode tables and the bit position, bias, and
reconstructed samples for valid and truncated channels against pinned FFmpeg.
