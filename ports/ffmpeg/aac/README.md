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

The registered decoder reads each access unit, dispatches its channel elements and extensions, and publishes the output frame. The float and fixed profiles share the same startup and window sequence rules. The LATM decoder also tracks configuration changes and preserves the exact AudioSpecificConfig bytes used by later packets. [Decoder startup](initialize/profile.vive) · [Access units](frame/frame.vive) · [Channel syntax](ics/window.vive) · [LATM transport](latm/decode/transport.vive)

The synthesis code handles long, short, low-delay and enhanced low-delay windows. Its cold table builders generate the cube-root, gain, sine and Kaiser–Bessel coefficients. HE-AAC adds spectral band replication and parametric stereo. USAC adds arithmetic decoding, frequency-domain reconstruction, spatial parameters and extension frames. [Synthesis windows](windows/overlap.vive) · [Coefficient tables](math_tables/README.md) · [SBR and parametric stereo](sbr/README.md) · [USAC](usac/frame.vive) · [MPEG Surround](usac/mps/entropy.vive)

The encoder selects its analysis window, schedules channel and element coding, writes access units, and decides when to retry at a different bit budget. The ADTS and LATM/LOAS muxers and demuxers can carry those packets through FFmpeg's normal container APIs. [Encoder](encoder/frame.vive) · [Container pipeline](containers/README.md)

## Compare the registered codecs

From the repository root, build stock and checked FFmpeg 8.1.1 products with the AAC codecs, their parsers, ADTS/LATM muxers, AAC/LOAS demuxers and native PCM formats. Enable the rawvideo encoder too. FFmpeg's upstream test selection requires it for all eight AAC encoding cases. Set `OUT` to the paired build root and `SAMPLES` to the FATE sample tree. The runner links clients against both builds and looks for installed providers under `$OUT/link`. [Paired build](../upstream/media.md#build-and-compare)

The shared runner checks those products together. It prints each exit code and log path, reports the total number of FATE targets and how many covered the encoder, and saves the individual results. Use `--list` to inspect the groups or repeat `--case` to rerun a specific failure.

```sh
WORK=$(mktemp -d)
python3 ports/ffmpeg/aac/check.py --list
python3 ports/ffmpeg/aac/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --samples "$SAMPLES" --case latm-transport --out "$WORK/latm"
python3 ports/ffmpeg/aac/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --samples "$SAMPLES" --out "$WORK/aac"
```

To include the held-out xHE-AAC/SBR streams, run `python3 ports/ffmpeg/aac/sbr/tests/usac_media.py encode "$EXHALE" "$SAMPLES" "$WORK/xhe"` with exhale 1.2.2, then pass `--xhe-media "$WORK/xhe"` to the runner. The ordinary decoder and checked decoder then read the same compressed bytes on both the selected CPU and forced-scalar paths. [Fixture generator](sbr/tests/usac_media.py)

## What the parser and spectral probes compare

The parser comparison generates ADTS and LATM streams with the stock encoder,
splits headers and payloads across input calls, and observes packet bytes, buffer
aliasing, timestamps, profile, bitrate, refusal and flush through
`av_parser_parse2`. It also compares PCM produced by the public float, fixed
and LATM decoders. The AAC FATE cases use their upstream sample references.

The [spectral block](spectrum/block.vive) walks window groups and scalefactor
bands. It runs pulse adjustment after Huffman decoding and applies fixed-point
dequantization last. Floating-point noise substitution uses the decoder’s
selected scalar-product and vector-scaling callbacks. The block comparison also checks callback
order, bit positions, floating exceptions and the coefficient prefix retained
when a spectral escape or coupling-channel decode fails.
