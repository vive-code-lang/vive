# AV1 decoding on NVIDIA hardware

FFmpeg’s registered `av1_nvdec` callback uses Surface to prepare the CUDA picture parameters, select reference surfaces, convert film grain and restoration fields, and describe each tile’s byte interval. A frame in one packet borrows that packet. Split tile groups append to a buffer that FFmpeg owns. CUDA structures, surface handles, allocation, and the actual driver submission remain in the native adapter.

The combined build option is `--enable-libvive-av1-nvdec`. Its caller object is present when FFmpeg enables `CONFIG_AV1_NVDEC_HWACCEL`. To compare the original and checked callbacks on a machine without an NVIDIA device, pass the pinned FFmpeg source, a configured FFmpeg build, and NVIDIA’s nv-codec-headers include directory.

```sh
python3 ports/ffmpeg/av1/nvdec/check.py \
  --source "$FFMPEG_SOURCE" --build "$FFMPEG_BUILD" \
  --headers "$FFNVCODEC/include" --out /tmp/vive-av1-nvdec
```

The offline test compares the complete SDK picture structure, selected surface, tile ranges, bitstream bytes, packet borrowing and allocation failures. To compare decoded pixels on a CUDA device, run both FFmpeg binaries with a hardware frame download. Use `p010le` for 10-bit input.

```sh
ffmpeg -hwaccel cuda -hwaccel_output_format cuda -c:v av1 \
  -i frames_refs_short_signaling.ivf -vf hwdownload,format=nv12 \
  -threads:v 1 -c:v rawvideo -f rawvideo frames.raw
```

On a GB300 with NVIDIA driver 580.126.16 and SDK headers n13.0.19.0, stock and checked FFmpeg 8.1.1 produced identical pixels for 190 frames and 54,700,800 downloaded bytes. The inputs exercised short-signaled references, nonuniform tiles, a switch frame, operating parameters, and 10-bit film grain applied or exported as side data. Both builds refused the 240×100 decoding-model sample because this device requires a height of at least 128.
