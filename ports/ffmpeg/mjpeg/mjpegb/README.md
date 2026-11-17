# Apple MJPEG-B and Media 100

The registered decoders share `packet.vive`. It interprets each field's offset table, passes bounded slices to the JPEG DQT, DHT, SOF and SOS readers, handles interlaced fields and delivers the decoded frame. Media 100 first applies FFmpeg's `media100_to_mjpegb` bitstream filter.

`check.py` compares the original and checked packet readers with the same marker responses. It observes handler order, cursor and scan extent, return codes, frame moves and logs. Run it with `--stock`, `--link` and `--work` pointing to a configured FFmpeg build, the provider library, and a temporary directory. Upstream's `fate-mjpegb` and `fate-media100` cover the publicly registered file paths.
