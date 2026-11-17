# VP9 on Windows

The four registered FFmpeg VP9 accelerators share the DXVA picture record. [Picture and segmentation packing](picture.vive) writes the SDK's 208-byte `DXVA_PicParams_VP9`. [Reference selection](references.vive) resolves surface IDs through FFmpeg so D3D12 also records which resources the picture uses.

[Bitstream submission](submit.vive) maps the device buffer, copies the compressed data, releases the mapping and submits the slice descriptor. [Slice packing](packet.vive) applies the 128-byte DXVA2/D3D11 padding rule and preserves the unpadded size on D3D12. A short buffer is released before the decoder returns an error. The legacy descriptor passed to the device carries the padded length only for that attempt, so a retry reads the same source bytes.

Use the FFmpeg package `vp9-windows` with the pinned [upstream builder](../../upstream/README.md). For a Windows cross build, set `CC`, `AR` and `NM` to the target toolchain. With these SDKs available, enable `dxva2`, `d3d11va`, `d3d12va` and `--enable-libvive-vp9-windows` in FFmpeg. The registered objects are `libavcodec/dxva2_vp9.o` and `libavcodec/d3d12va_vp9.o`.

The SDK structures, COM mapping, resource ownership and device submission use the native Windows interfaces. The original DXVA2 code is by Hendrik Leppkes and the D3D12 implementation by Wu Jianhua, under LGPL-2.1-or-later.
