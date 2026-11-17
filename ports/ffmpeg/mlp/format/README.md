# Raw MLP and TrueHD

The two FFmpeg registrations share a Surface probe and header. The probe follows access-unit lengths between major sync words. The header reads the format’s sample-rate selector, sets the stream clock when the selector specifies a rate, and puts the bytes back for the first packet. Both registrations use the [shared raw demuxer](../../rawformat/demux) for stream creation and packet reads.

Run the public AVFormat differential against a built FFmpeg 8.1.1 tree with the official lossless audio samples.

```sh
python3 ports/ffmpeg/mlp/format/check.py --stock /path/to/ffmpeg-build \
    --samples /path/to/fate-samples --out /tmp/mlp-format-check
```

It checks both probe scores around the detection threshold, all rate selectors, short reads, real allocation failures, and packet contents on files and pipes.
