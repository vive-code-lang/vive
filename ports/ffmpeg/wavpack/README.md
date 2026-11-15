# WavPack

The registered FFmpeg decoder, encoder, WV demuxer and WV muxer use checked Vive code. The decoder covers PCM and DSD block dispatch, residual and predictor processing, output planes and frame lifetime. The encoder selects channel groups, prepares and scores predictors, codes residuals and writes block records. The demuxer reads file headers, stream metadata and packets. The muxer writes blocks and finishes the stream. FFmpeg supplies AVIO, AVFrame and AVPacket storage, callback registration, and APE tag handling.

The ordinary media build enables all four providers. From the repository root, with the native compiler built, run

```sh
python3 ports/ffmpeg/upstream/media_build.py --mode vive --cc clang --archive /path/to/ffmpeg-8.1.1.tar.xz --out /tmp/vive-ffmpeg
```

The individual decoder, encoder, format and mux directories also have build commands. Their checked exports use the same compiler and runtime as the rest of the media build.

For an isolated decoder comparison, `decoder/build.py` takes a positional `stock` or `vive` mode; see `--help` for its required `--core`, `--archive` and `--out` paths. Use the media build when checking interactions among the decoder, encoder and WV container providers rather than treating an isolated decoder build as coverage of all four.
