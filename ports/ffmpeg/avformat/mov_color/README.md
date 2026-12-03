# MOV color parameters and ICC profiles

The MOV reader accepts QuickTime `nclc`, ISO `nclx` and embedded ICC
profiles (`prof`). A profile can belong to a video stream or to a HEIF item
whose stream has yet to be created. Surface preserves that ownership, the
numeric range field, FFmpeg's color-name fallback and partial reads.

The writer selects the color box from track parameters, container mode,
ICC availability and the MOV flags. FFmpeg supplies its color catalogs,
AVIO streams, side-data allocation and size backpatching.

Configure the pinned build with `--enable-libvive-mov-color`. The public
HEIF case uses the `xstack` filter for its image grid.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/mov_color/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES"
```

The public comparison checks the original 632-byte HEIF profile in MOV and
MP4, numerical colors in both formats, full container bytes, stream metadata,
and decoded HEVC frames.
