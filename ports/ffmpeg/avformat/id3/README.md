# Shared ID3 metadata

The `id3` package registers [ID3v1 trailer reads](v1.vive), [ID3v2 header matching and length](header.vive), [extra records](extras/records.vive) and [ID3v2 writing](write/writer.vive). The extra-record worker handles pictures, encapsulated objects, chapters, private metadata and their release. FFmpeg supplies the AVIO streams, dictionaries, allocation and public metadata objects. The main ID3v2 tag walker and text decoding still execute in the pinned C reader.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `MP3_DIR` to the directory containing the `mpeg*.mp3` inputs.

```sh
python3 ports/ffmpeg/avformat/id3/extras/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --samples "$MP3_DIR" --work "$OUT/extra-records"
```

The direct comparison uses the configured translation unit for each arm, including its private record API. The media comparison wraps each `mpeg*.mp3` in ID3v2.2, v2.3 and v2.4 tags and runs the actual ffprobe binaries. Both hosts matched on 1,898 direct cases and three tagged versions of the FATE MP3 conformance sample. The tagged files produced five cover pictures, four chapters and 656 packets in total.
