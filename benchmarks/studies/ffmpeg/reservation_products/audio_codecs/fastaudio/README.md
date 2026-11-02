# FastAudio registered stereo decoding

The default decodes the first genuine B7 packet. The longer case preserves 64 consecutive packets and the synthesis state between them. The original C clients separately measure the warmed AVCodec CPU/wall interval and Callgrind instructions in send/receive. Whole-movie qualification compares all 25,554,944 interleaved float bytes. The checked variants use the original strict, ambient and target-fact providers under round-to-nearest.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build fastaudio \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 16
./benchmarks/bench study ffmpeg-port-fastaudio -- --cache "$CACHE"
./benchmarks/bench study ffmpeg-port-fastaudio -- --cache "$CACHE" --job git-sixty-four-instructions --rounds 2
```

The prepared default took 0.53 seconds on a Xeon Platinum 8573C. Three rounds over all ten jobs took 24.97 seconds. Building the historical compiler and registered products with the shared FFmpeg SDK prepared took 364.98 seconds. On the official SDK the ambient provider took 0.45× native time over 64 packets and executed 1.16× the marked instructions. The two observers measure different properties of the same decoded data. See [the fresh results](results/xeon-8573c.json), [the individual observations](results/samples.jsonl.gz) and [the historical measurements](results/historical.json).

Preparation downloads the original B7 movie from its recorded public sample URL, or accepts `--input movie=/path/to/B7.moflex`. The repository records the packet and PCM witnesses. The study records both FFmpeg 8.1.1 source distributions and the checked provider revisions in [its manifest](study.json). FFmpeg patch context retains the upstream terms. See [the FFmpeg notices](../../../../../../ports/ffmpeg/upstream/licenses).
