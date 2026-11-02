# Registered audio reversal

The FFmpeg graph queues complete audio frames and drains them in reverse order. The original client measures feeding and draining with separate thread CPU clocks. Its output check verifies every sample in every channel and each timestamp. Select a packed or planar layout, the sample count and the release origin.

```sh
./benchmarks/bench study ffmpeg-port-reverse-audio
./benchmarks/bench study ffmpeg-port-reverse-audio -- --job git-drain-planar-s64-eight-channel-257
./benchmarks/bench study ffmpeg-port-reverse-audio -- --job git-full-drain-planar-s64-eight-channel-257-block-0
./benchmarks/bench study ffmpeg-port-reverse-audio-guest -- --case git-planar-s64-eight-channel-257
```

Prepare `reverse-audio` with `reservation_products/prepare.py build` and set `VIVE_FFMPEG_CACHE` to its product cache. The short jobs use 24 frames. The full jobs retain the 192- or 384-frame schedules, six inner rounds and the original seed for the selected shape and block. `historical-linux.json.gz` lists the available blocks for each origin. The guest-instruction diagnostic collects only `areverse_request_frame` and compares the full output of all five registered implementations.

Two Linux windows timed 1,920 short-job processes. In a further 480 processes, three planar shapes used their original frame counts. On the Git-origin eight-channel, signed 64-bit, 257-sample shape, the selected word implementation took 1.094 and 1.090 times the stock 24-frame drain clock. At 384 frames the ratios were 1.058 and 1.074. The official release's 384-frame ratios were 1.021 and 1.019, with both intervals spanning parity.

Both release origins produced identical guest counts on the short fixtures. For eight-channel planar signed 64-bit data, stock executed 231,423 instructions and the word implementation executed 438,413. Its 192 calls to `vive_reverse_samples` accounted for 405,120 instructions. For planar float stereo the counts were 62,655 and 89,621, with 48 calls to the checked service. Packed signed 16-bit stereo favored the word implementation at 48,629 versus 99,471 instructions. Both stereo shapes use a four-byte swap. Packed stereo calls it once per frame and planar stereo twice. See `qualified-linux.json.gz` for the individual feed and drain clocks, paired intervals, service counts and matched output sizes. [Planar audio reversal issue #232](https://github.com/vive-code-lang/vive/issues/232)
