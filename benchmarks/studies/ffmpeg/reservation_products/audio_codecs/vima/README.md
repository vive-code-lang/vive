# VIMA registered stereo decoding

The ordinary case skips the large first packet and decodes the actual second adaptive packet. The full case preserves all 16 packets in the Ronin movie. The timed client validates all stereo PCM before clocking AVCodec and frame release. A separate client counts only send/receive. The whole-movie command checks all 382,200 PCM bytes.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build vima \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 16
./benchmarks/bench study ffmpeg-port-vima -- --cache "$CACHE"
./benchmarks/bench study ffmpeg-port-vima -- --cache "$CACHE" --job git-movie-instructions --rounds 2
```

The prepared default took 0.52 seconds on a Xeon Platinum 8573C. Three rounds over all ten jobs took 18.03 seconds. Building the historical compiler and registered products with the shared FFmpeg SDK prepared took 218.74 seconds. The compact provider took 0.71× native time on the ordinary packet and 0.54× over all 16 packets on the official SDK. It executed 0.94× native guest instructions over the complete packet sequence. See [the fresh results](results/xeon-8573c.json), [the individual observations](results/samples.jsonl.gz) and [the historical measurements](results/historical.json).

Preparation downloads the original FATE Ronin movie or accepts `--input movie=/path/to/ronin_part.znm`. The packet and PCM witnesses include the independent 5,880-byte ordinary-packet slice. The study records both FFmpeg 8.1.1 source distributions and the checked provider revisions in [its manifest](study.json). FFmpeg patch context retains the upstream terms. See [the FFmpeg notices](../../../../../../ports/ffmpeg/upstream/licenses).
