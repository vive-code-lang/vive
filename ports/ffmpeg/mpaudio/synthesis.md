# Fixed subband synthesis

`mp3_synth_fixed` turns one channel’s 32 fixed subband samples into 32 signed PCM samples. Ordinary Vive performs the five DCT32 butterfly passes, fixed window accumulation, dither propagation and saturation. The source carries the pinned decimal-to-fixed cosine values and the 512 mirrored synthesis-window entries as checked tables. It uses a 128-byte caller scratch area and a 4,096-byte channel history. The synthesis offset is per channel.

FFmpeg carries one dither residual through its channel-then-slot decode order. The caller supplies stride one for a plane or two for interleaved stereo. Both sample byte orders are admitted. [Source](synthesis.vive) · [Native ABI](synthesis.h)

The direct comparison used the actual portable `ff_dct32_fixed` and `ff_mpa_synth_filter_fixed` from FFmpeg 8.1.1. All 960 DCT cases and 11,200 consecutive filter slots matched, including the full history, offsets, dither, untouched interleaved samples and every PCM word. These cases exercised both strides, byte orders, all starting ring offsets, impulses, zero, signed extremes, Q23 samples, full-width random words and 139,813 clipped samples. Ten invalid span or scalar inputs refused before publishing state or samples.

A separate test recompiled the registered fixed decoder with only its synthesis call redirected to the ordinary export. The file and pipe comparisons each took 77,688 synthesis calls across 26 inputs. Every packet, post-trim frame timestamp and PCM byte matched the stock fixed decoder. Seekable input produced 4,893,982 bytes of S16LE. The corresponding pipes produced 4,914,572 bytes. Release and ASan/UBSan runs gave the same results. The sanitized jobs instrumented the checked exports, probes, client and recompiled fixed decoder. The remaining FFmpeg dependencies used release objects. This was a test-only substitution at the actual registered call site. [Normalized evidence](results/synthesis.json)

The upstream fixed transform, synthesis arithmetic and table data retain their FFmpeg LGPL 2.1-or-later notice. [Upstream license](../upstream/licenses/COPYING.LGPLv2.1)

```sh
python3 ports/ffmpeg/mpaudio/synthesis_check.py --sanitize \
  --registered .research-cache/ffmpeg/mpaudio-registered/layer3 \
  --lame /path/to/libmp3lame \
  --report ports/ffmpeg/mpaudio/results/synthesis.json
```
