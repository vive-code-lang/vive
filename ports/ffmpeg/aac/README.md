# AAC

The `aac-parser` provider implements ADTS and LOAS frame finding for FFmpeg’s
`aac` and `aac_latm` parsers. It also reads MPEG-4 AudioSpecificConfig, including
explicit channel and frequency fields, SBR/PS extensions and the ALS header.
FFmpeg supplies its parser buffer and timestamp ring. The checked workers select
frame boundaries and advance the bit reader. [ADTS parser](parser/parser.vive) ·
[LOAS parser](latm/read/read.vive) · [AudioSpecificConfig](config/config.vive)

The `aac-classic` provider supplies the registered floating-point and fixed AAC
decoders with channel layout, individual channel stream headers, scalefactors,
spectral Huffman decoding and dequantization, noise and pulse data, stereo and
coupling, temporal noise shaping, Main prediction and long-term prediction.
The same provider reads LATM mux configuration and payload lengths and the USAC
gain and complex-prediction fields. [Decoder exports](classic/build.py) ·
[FFmpeg registrations](classic/ffmpeg.patch)

Build ordinary stock and checked FFmpeg 8.1.1 products with the AAC codecs,
AAC and LATM parsers, ADTS and LATM muxers, AAC and LOAS demuxers and s16le
PCM input and output. Run the public parser comparison with

```sh
python3 ports/ffmpeg/aac/parser/check.py --stock "$STOCK" --vive "$VIVE" --out "$WORK/parser"
make -C "$STOCK" fate-aac SAMPLES="$SAMPLES"
make -C "$VIVE" fate-aac SAMPLES="$SAMPLES"
```

The parser comparison generates ADTS and LATM streams with the stock encoder,
splits headers and payloads across input calls, and observes packet bytes, buffer
aliasing, timestamps, profile, bitrate, refusal and flush through
`av_parser_parse2`. It also compares PCM produced by the public float, fixed
and LATM decoders. The AAC FATE cases use their upstream sample references.
