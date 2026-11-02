# Encoded speech fixtures

Each file contains 276 mono speech frames, or 5.52 seconds. These are the original inputs from the AMR decoder studies of October 30, 2026. The fixed files cover all eight narrowband modes and all nine wideband modes. Each mixed file cycles through its band's modes once per frame. The package contains 19 encoded streams and 163,841 bytes.

The original generator synthesized “A small radio sends a clear signal. Each frame holds twenty milliseconds of audio.” using Carnegie Mellon Flite's `slt` voice through FFmpeg's `lavfi` input. It resampled to signed little-endian 16-bit mono PCM at 8,000 Hz for narrowband and 16,000 Hz for wideband, then padded the last 20 ms frame with zeros.

```sh
ffmpeg -v error -nostdin -y -f lavfi \
  -i 'flite=voice=slt:text=A small radio sends a clear signal. Each frame holds twenty milliseconds of audio.' \
  -ar 8000 -ac 1 -c:a pcm_s16le -f s16le nb-synth.s16
```

The wideband generation used `-ar 16000`. The historical package record identifies the voice and filter but does not record a Flite package revision.

Each fixed and mixed stream had its own fresh encoder. Narrowband used PacketVideo's OpenCORE AMR-NB encoder, Ubuntu `libopencore-amrnb0` version `0.1.6-1build1`. The generator called `Encoder_Interface_init(0)` and supplied 160 samples, the selected mode and a force-speech flag of one to `Encoder_Interface_Encode`. Wideband used VisualOn's AMR-WB encoder, Ubuntu `libvo-amrwbenc0` version `0.1.3-2build1`. It called `E_IF_init()` and supplied 320 samples, the selected mode and a DTX flag of zero to `E_IF_encode`. The generator checked the returned frame type before writing each frame after the AMR or AMR-WB magic. The upstream and package notices accompany the fixtures. [Flite](licenses/flite.txt) · [OpenCORE](licenses/opencore-amr.txt) · [VisualOn](licenses/vo-amrwbenc.txt)

The historical correctness runs also used DTX, truncated frames and multichannel headers. The registered decoder clocks used the fixed and mixed speech streams. [Historical cohorts](../history.json)
