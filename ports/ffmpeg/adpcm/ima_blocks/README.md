# Block IMA ADPCM decoders

The registered FFmpeg decoders use Surface for packet lengths, predictors, step indices, nibble order and PCM output. FFmpeg allocates each frame through its buffer callback, preserves the channel history between packets and publishes the reported sample count. The IMA step table and four-bit WAV stripe loop are shared with the standalone PCM exports.

The provider covers 4XM and the IMA WAV, Xbox, QuickTime, DK3, DK4, DAT4, RAD, SMJPEG, ISS and AMV formats. WAV accepts 2-, 3-, 4- and 5-bit codes. QuickTime retains the predictor's low seven bits when the packet header agrees with the preceding channel state. DAT4 carries channel state across packets and accepts up to 14 channels. DK3 decodes its coupled sum and difference predictors. Xbox decodes the final sample and excludes it from the published frame.

Run the public FFmpeg packet comparison with two configured 8.1.1 build directories.

```sh
python3 ports/ffmpeg/adpcm/ima_blocks/check.py \
  --stock /path/to/stock --vive /path/to/vive --out /tmp/ima-block-check
```

The runner compares signed PCM, frame format, channel count, timestamps, error returns, warning and error messages, retained frames, allocator refusal, flush and drain. Its repeated QuickTime headers distinguish continuation from reseeding. The saved [qualification](qualification.json) also identifies the FATE media and standalone WAV checks exercised on Darwin arm64.
