# JPEG application markers and comments

`markers.vive` interprets APP and COM payloads in the registered decoder. It owns color and field tags, JFIF aspect ratios, JPS stereo selection, ICC chunk numbering and EXIF admission. It publishes the byte cursor at the same points as FFmpeg, including early JFIF thumbnail returns and allocation failures. The native adapters provide AVFrame and decoder storage, logging, the TIFF parser and native allocation. Frame delivery assembles the accepted chunks.

With a configured upstream build, compare the registered functions and their partial state with the upstream source:

```sh
python3 ports/ffmpeg/mjpeg/metadata/check.py --stock "$stock" --link "$link" --work "$scratch"
python3 ports/ffmpeg/mjpeg/metadata/frames.py --stock "$stock" --vive "$vive" --seed "$jpeg" --work "$scratch/frames"
```

The second check sends 15 successive packets through a public MJPEG decoder. It compares emitted ICC bytes, EXIF orientation, stereo layout and sample aspect ratio.
