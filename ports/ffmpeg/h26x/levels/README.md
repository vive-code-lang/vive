# AVC and HEVC profile and level selection

The `h264_metadata` and `hevc_metadata` bitstream filters call these selectors for `level=auto`. Surface applies the profile constraints, bitrate and picture-size limits, tiling restrictions and decoded-picture-buffer rules. [The checked descriptor tables](descriptors.vive) supply the selector and materialize FFmpeg’s native descriptor arrays. Returned pointers preserve the public names, scalar fields and ordering. [Surface selectors](levels.vive)

```sh
python3 ports/ffmpeg/h26x/levels/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/levels/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/levels/check.py "$BUILD/stock" "$BUILD/vive" "$FATE"
```

On Apple arm64, 13,520 AVC level choices, 32,768 HEVC profile choices and 65,536 HEVC level choices matched stock. Both builds passed FFmpeg’s own `h264-levels` and `h265-levels` FATE tests. The registered filters matched all 1,767,635 output bytes on the BBC2 AVC sample and all 283,483 bytes on the Sony HEVC conformance stream. [Differential checks](check.py)
