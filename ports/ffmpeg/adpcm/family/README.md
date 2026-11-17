# FFmpeg ADPCM packet codecs

FFmpeg 8.1.1 registers 57 decoders in `libavcodec/adpcm.c` and 11 encoders in `libavcodec/adpcmenc.c`. The Vive build assigns their descriptors to checked Surface procedures. The decoder table selects the callback at compile time. The [decoder profiles](lifecycle.vive) choose the sample layout, validate channels and block sizes, and seed predictors and step indices on open and flush. FFmpeg allocates packets and frames, and the procedures write directly into their buffers.

| Decoders | Implementation |
| --- | --- |
| Yamaha and Dreamcast AICA | [Yamaha](../README.md) |
| Microsoft, Creative CT, Sound Blaster Pro, SWF and Zork | [Voice](../voice/) |
| IMA WAVE, Xbox, QuickTime and other header-based IMA formats | [Block IMA](../ima_blocks/) |
| Game IMA streams, including HVQM | [Game IMA](../ima_game/) |
| Electronic Arts | [EA](../ea/) |
| Sony and Nintendo consoles and MTAF | [Console formats](../console/) |
| Argo, AGM and Circus | [Game formats](../game/) |
| Sanyo recorders | [Sanyo](../sanyo/) |

The [encoders](../encoders/) share predictor updates with the decoders. Their output can depend on state across packets and, in trellis mode, on which quantized histories survive the search. The encoder notes describe an uninitialized output byte in FFmpeg's mono MS trellis path and the defined failure when an SWF search runs out of states.

Build stock and checked executables from the pinned FFmpeg archive, then compare their public libavcodec observations.

```sh
python3 ports/ffmpeg/adpcm/family/build.py stock --gpl --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/adpcm/family/build.py vive --gpl --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/adpcm/family/check.py --build "$OUT" --out "$OUT/results"
```

FFmpeg's `--enable-gpl` selects eight optional game decoders, including N64, PSXC and HVQM. The full comparison exercises them. Omit `--gpl` to build the ordinary profile. FFmpeg's [CRI ADX](../adx/), [LucasArts VIMA](../vima/) and [G.722/G.726](../telephony/) implementations have their own translation units and registered tests.

On Apple M5 Max, the combined Surface build and stock FFmpeg passed all 16 applicable upstream `fate-acodec-adpcm-*` targets. The eight packet-test groups passed, including 1,088 IMA game packet submissions, 440 console packets and 204 encoded packets. A separate comparison of the registered open and flush callbacks matched return codes, sample formats and complete decoder state in 19,950 configurations.
