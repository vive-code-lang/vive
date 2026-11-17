# ATSC A/53 closed captions

The registered FFmpeg A/53 functions share a checked Surface implementation. It writes the T.35 country, provider, GA94 identifier, caption triplets and marker byte. The reader accepts the processing flag and triplet count, validates the marker’s position and appends captions across fields. It stages the triplets before growing the destination buffer. The native adapter owns the AVFrame side-data lookup and FFmpeg allocation. [Surface implementation](captions.vive)

```sh
python3 ports/ffmpeg/h26x/a53/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/a53/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/a53/check.py "$BUILD/stock" "$BUILD/vive" \
    --avc "$FATE/h264/bbc2.sample.h264"
```

On Apple arm64, both original FFmpeg entry points matched on 8,348 observations across packet flags, truncated fields, retained buffers, allocation refusals and prefix lengths. An inserted GA94 packet produced identical decoded AVC frame metadata, including the added caption side data. [Differential runner](check.py)
