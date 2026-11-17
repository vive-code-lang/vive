# ProRes RAW frame headers

The registered `prores_raw` parser uses Surface to interpret the profile tag, vendor color information and frame dimensions. FFmpeg publishes the borrowed input packet and maps the result to its public enums. [Header reader](frame.vive) · [FFmpeg adapter](prores_raw_parser_adapter.h)

The `aprn` and `aprh` tags update the profile even when a later header field is invalid. Once the packet size, signature and header-length fields pass, FFmpeg reads missing fields as zero. A packet ending at the header-length field can therefore publish a frame with zero dimensions. An unknown vendor resets the transfer characteristic and preserves the previous color primaries.

Compare stock and checked FFmpeg 8.1.1 build directories containing static `libavcodec` and `libavutil` with the `prores_raw` parser enabled. The public client reuses one context across short inputs, invalid headers and vendor changes.

```sh
python3 ports/ffmpeg/prores/raw_parser/check.py "$STOCK_BUILD" "$VIVE_BUILD"
```
