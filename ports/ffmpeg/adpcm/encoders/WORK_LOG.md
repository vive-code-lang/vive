# Registered ADPCM encoders

The FFmpeg 8.1.1 registration patch selects the checked encoder for all eleven
codecs in `libavcodec/adpcmenc.c`. The original FFCodec descriptors continue to
own their advertised formats, layouts, sample rates and capabilities. The C
adapter allocates packets and encoder scratch, binds each input channel, and
commits predictor state when every channel has succeeded.

Surface computes the block geometry, writes Microsoft coefficient extradata,
searches or quantizes each channel, and packs the result. Separate IMA paths
cover QuickTime's rounded steps, ALP's delta, and each container's channel
order. Argo tries both prediction modes and all 16 shifts. The shared trellis
preserves FFmpeg's heap order, 128-sample path freezing, and generation reuse.

## Verification

Run `check.py --stock STOCK_BUILD --vive VIVE_BUILD --out OUTPUT` against
two FFmpeg builds with all eleven encoders enabled. It records the registered
public API's return codes, configuration, extradata, timestamps and raw packet
bytes in each output directory.

On macOS arm64 the public comparison passed for 118 configuration attempts,
49 successful opens and 204 packets (147,046 bytes). The inputs covered mono
and stereo, greedy encoding, trellis depths 1 and 5, repeated frames, odd
short frames, allocation refusal and flush. Direct comparisons with the stock
frame callback also matched 6,200 greedy packets and final states across the
eleven codecs and both PCM byte orders. In 123 direct trellis cases, all
22,674 codes and all final states matched, including path freezing, generation
rollover and frontier sizes through 65,536.

All 16 applicable upstream `fate-acodec-adpcm-*` targets passed in both
FFmpeg 8.1.1 arms. Each target exited 0 and wrote a passing FATE receipt.
They cover Argo, ALP, APM, QT, SSI, WAV, WS, MS, Flash and Yamaha, including
all five upstream trellis targets and Flash in both FLV and WAV. AMV has
public packet coverage. The checked CLI linked the patched `adpcmenc.o` and
four exported Surface roots with the stock build's libraries, so both arms
used stock decoders and muxers.

Three upstream behaviors affect interpretation.

- On mono Microsoft ADPCM trellis, FFmpeg searches only half the available
  samples. Its last byte ORs a code with one uninitialized scratch byte. In
  ten public packets the comparison checked every other byte, including the
  untouched packet suffix, and required the stock byte to retain the checked
  encoder's set bits. Changing the stock scratch fill from 0x00 to 0xf0 on
  52 zero samples changed packet byte 19 from 0x00 to 0xf0.
- FFmpeg's IMA search can discard its entire frontier on a large jump. With
  predictor −32768, step index 0 and frontier width 2, the samples −24000
  and 32767 reproduce a null dereference in stock. The checked encoder returns
  `AVERROR_INVALIDDATA`. A registered stereo test confirmed the following
  packet matches a fresh encoder even if its left channel finished first.
- Stock permits a nonzero trellis setting when opening ALP, then asserts on
  the first frame. The replacement retains that behavior. The public matrix
  compares the open result and omits frame submission for this combination.
