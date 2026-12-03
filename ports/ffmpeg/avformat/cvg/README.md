# Argonaut CVG

The [reader](input.vive) identifies the extension-gated format, reads the stored checksum on seekable inputs, publishes loop and reverb metadata, and timestamps mono PlayStation ADPCM blocks. Five game sounds use a nonstandard playback rate. Their filename, header and checksum must all match. Pipe inputs use the format’s default rate because their footer cannot be read before playback.

The [writer](output.vive) validates the stream and output options, updates the checksum while writing each packet, appends the footer and seeks back to publish the final size. Remuxing preserves the compressed audio bytes.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root.

```sh
python3 ports/ffmpeg/avformat/cvg/check.py --stock "$STOCK" --vive "$CHECKED"
```

The check exercises file and pipe inputs, all five rate overrides, malformed headers and packets, seeks, output options, and refusal of a nonseekable destination. Its counting AVIO sink reaches the format’s 32-bit output-size limit using one reusable packet. If the stock release retains only executable files, `--stock-sdk` selects an unmodified build of the same revision for the native callback clients.
