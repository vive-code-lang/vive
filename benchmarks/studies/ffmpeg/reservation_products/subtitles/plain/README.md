# Plain-text subtitle decoders

This study opens the registered FFmpeg `text` or `vplayer` decoder once, renders repeated packets to ASS with `avcodec_decode_subtitle2`, and releases every subtitle. The thread CPU clock includes rendering and release. The separate PJS and SubViewer1 jobs start FFmpeg, read through a file or pipe and render the complete ASS stream.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build text-subtitles \
    --cache /path/to/cache --archive /path/to/n8.1.1.tar.gz --jobs 8
./benchmarks/bench study ffmpeg-port-text-subtitles -- --cache /path/to/cache
./benchmarks/bench study ffmpeg-port-text-subtitles -- --cache /path/to/cache \
    --job held-vplayer-2048-full --rounds 7 --cpu 2 --artifacts /path/to/run
```

The held cases use the original 40-, 256-, 2,048- and 4,096-byte packets. Small runs decode 64–1,024 events. The `-full` cases retain the historical 22,000, 12,000, 3,000 and 1,200 calls. A separate qualification records every ASS string and its published rectangle fields, including changes in read order. Use `--input fate=/path/to/fate` for the original PJS and SubViewer1 files.

The three arms use pristine C, an independent C correction that publishes subtitle rectangles only after rendering succeeds, and the checked Vive provider. All five decoder names are registered. The earlier STL coverage exercised behavior without a separate clock.

Two Linux windows measured 888 processes on an Intel Xeon Platinum 8573C. Each window compared 132,927,000 bytes of held observations and 14,118 bytes of complete command output. Checked decoding of the 2,048-byte `vplayer` packets took 0.301× the stock thread CPU time in both windows. The four file/pipe command ratios ranged from 0.985× to 1.002×.

`historical-linux.json.gz` contains the original two-source trials. `qualified-linux.json.gz` records the fresh per-arm samples. The public source delta restores the checked provider at `d5993e67d`; the captured checked C rebuilds its two exported roots without a historical Lean installation.
