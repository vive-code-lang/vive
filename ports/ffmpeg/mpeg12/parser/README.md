# MPEG-1/2 video parser

The [frame scanner](frame.vive) carries start codes and paired-field state
across packet boundaries. It returns timestamp offsets to FFmpeg's parser
clock. The [header reader](headers.vive) applies sequence, picture and
extension fields, including chroma format, dimensions, frame rate, bitrate,
repeat count and field order. FFmpeg owns packet storage and checks requested
dimensions against the caller's pixel limit.

Enable `--enable-libvive-mpeg12-parser` in the candidate build. From the
repository root, run the registered parser and codec checks.

```sh
python3 ports/ffmpeg/mpeg12/parser/check.py "$stock" "$checked"
python3 ports/ffmpeg/mpeg12/check.py "$stock" "$checked" --sample "$samples/mpeg2/sony-ct3.bs"
```

On M5 Max, 384 public parser histories matched across one-byte splits, longer
chunks, complete frames and rejected dimensions. The registered codecs and
parser produced identical encoded packets, frame checksums and probe metadata
on four generated MPEG-1/2 streams and identical decode results on the HHI
4:2:2 and Sony CT3 samples. The stock and checked builds both passed FFmpeg's
`fate-mpeg2-field-enc`, `fate-mpeg2-ticket186` and `fate-mpeg2-ticket6677`.
The field-encoding reference covers its first 30 frames. Its damaged final
frame varies across repeated stock runs.
