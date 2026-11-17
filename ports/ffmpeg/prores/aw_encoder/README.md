# ProRes AW software encoder

FFmpeg registers the Anatoliy Wasserman encoder under both `prores` and `prores_aw`. Surface selects the profile, writes the frame and picture headers, gathers the input planes, transforms and quantizes each block, and writes the coefficient and alpha bitstreams. Each slice starts with the previous slice’s quantizer. On a complete interior tile, the encoder can retry in one direction to approach the profile’s target packet size. [Frame and slice encoding](frame.vive) · [Profile and matrix setup](policy.vive) · [Coefficient coding](coefficients.vive)

The adapter borrows each AVFrame plane with its own signed pitch, supplies codec-owned scratch storage, allocates the AVPacket through FFmpeg and reports diagnostics. The Surface gatherer preserves the different luma and chroma block orders and the AW bitstream’s right-edge alpha padding. [Pixel gathering](pixels.vive) · [Alpha coding](alpha.vive) · [FFmpeg callbacks](aw_encoder_adapter.h)

Both field pictures use the macroblock grid that the ProRes decoder derives from the frame height. At a height of 33, for example, each picture carries two slice rows. The top field’s last tile repeats the real 33rd line. The bottom field’s last tile pads the shorter field. The pinned AW encoder emits only one bottom slice row in this case, which its decoder rejects.

The shared ten-bit forward transform expresses FFmpeg’s integer butterfly as even and odd dot products with the same intermediate rounding. This software is based in part on the work of the Independent JPEG Group. [Forward transform](../forward_dct.vive) · [Original copyright and conditions](../IJG-LICENSE.txt)

Run the public encoder and decoder comparison against matching FFmpeg 8.1.1 build directories. It retains the complete packets, visible decoded samples, metadata and refusal diagnostics in the work directory. The signed alpha edge and independent chroma-pitch cases compare two storage layouts of the same logical image. Stock receives positive, matching chroma pitches for those two controls.

```sh
python3 ports/ffmpeg/prores/aw_encoder/check.py --stock "$STOCK_BUILD" --vive "$VIVE_BUILD" --work /tmp/vive-aw-check
```
