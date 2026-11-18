# CRI ADX

The registered FFmpeg 8.1.1 `adpcm_adx` encoder, decoder and `adx` parser call [codec.vive](codec.vive). The decoder reads inline headers and packet extradata, checks whole-channel packet geometry and applies the two-tap predictor to signed nibbles. It publishes only complete channel groups. A marker in a later channel still leaves the preceding channels' histories updated. The encoder finds the scale from the original samples, quantizes using reconstructed history and writes the first-packet header and final drain marker. The parser retains its rolling signature and outstanding byte count across input fragments.

Coefficient arithmetic uses binary64, then narrows each result to binary32 before calling the host's `lrintf`. Host `cos` and `lrintf`, AVFrame and AVPacket allocation, channel-layout updates, the FFmpeg frame combiner, buffer lifetimes and callback registration remain native. The codec comparison uses FFmpeg’s original demuxer and raw muxer. The checked ADX/AHX container reader is maintained [with the format ports](../../avformat/adx/README.md).

Build both arms with the pinned FFmpeg codeload archive. Run from the repository root.

```sh
python3 ports/ffmpeg/adpcm/adx/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/adpcm/adx/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/adpcm/adx/check.py --build "$build" --out "$results"
```

The comparison runs FFmpeg's upstream `fate-acodec-adpcm-adx`, compares encoded and decoded bytes for files and pipes, and uses the registered libavcodec APIs to exercise frame splitting, encoder draining, six-channel decoding, truncated input, end markers, packet extradata, allocation refusal and decoder flushing. The packet client also compares the LPC coefficients across cutoff frequencies and sample rates.

On macOS arm64 both upstream FATE invocations exited 0. The paired check matched all 24 file/pipe products and the 66,268-byte API trace, including 2,048 coefficient pairs. The four registered FFmpeg objects imported all eleven expected Surface roots. The first hybrid FATE run exposed a signed PCM store error. The [qualification summary](qualification.json) records the initial failure and final verdicts.
