# RIFF INFO and chunk framing

`--enable-libvive-riff-info` selects the shared RIFF INFO and tag functions in FFmpeg 8.1.1. WAV and AVI use the same functions. The [reader](read.vive) walks LIST entries, accounts for odd-length padding, transfers each allocated value to the dictionary and handles partial reads. The [writer](write.vive) emits ordered INFO tags and patches chunk lengths through the caller's AVIO context. Its [checked tables](tables.vive) define the INFO tag order and the public metadata conversion map.

Run the public API comparison against matching pristine and selected FFmpeg build directories.

```sh
python3 ports/ffmpeg/riff/info/check.py STOCK CANDIDATE --out /tmp/riff-info
```

The client compares return values, metadata, native log events, seek and write callbacks, and output bytes. Cases include short reads, allocation errors, seek failures and callbacks that change the dictionary or replace the active output.
