# AHX framing and Opus gain

The registered `ahx_to_mp2` filter changes the output codec to MP2 and zero-pads packets shorter than 1,044 bytes. The checked worker releases the received packet if growth fails. The registered `opus_metadata` filter writes the signed gain into the output header and forwards packet references intact. FFmpeg supplies buffer growth, packet transfers, AVOptions and codec parameters.

Enable `--enable-bsf=ahx_to_mp2,opus_metadata` in both FFmpeg 8.1.1 builds. Upstream requires `--enable-gpl` for the AHX registration. The checked build also enables `--enable-libvive-bsf-audio-framing` and links the package archive.

Run the same public AVBSF client against the two builds. It compares header and packet bytes, allocation refusals, metadata, buffer release, drain and flush.

```sh
python3 ports/ffmpeg/bsf/audio_framing/check.py \
  --stock "$stock_build" --checked "$checked_build" --out "$scratch/audio-framing"
```

Use `--filter opus_metadata` to run the Opus client on a build using the default license profile.

On Darwin arm64, the two-filter client matched all 52,192 trace bytes across 43 packets, two refused allocations and 19 rejected short headers. [Registered comparison](results.json)

The filter logic follows FFmpeg 8.1.1 under LGPL-2.1-or-later. Paul B Mahol wrote the upstream AHX filter. [Upstream licenses](../../upstream/licenses/)
