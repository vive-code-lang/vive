# MPEG video macroblock reconstruction

[The Surface procedure](blocks.vive) selects forward and backward prediction,
computes which reference rows a frame thread must await, and schedules
inverse transforms for coded blocks. It handles the luma/chroma layout,
field strides, reduced resolution, quantizer choice and discard policy.
FFmpeg binds picture storage, waits and the selected transform callbacks.

Enable `--enable-libvive-mpv-reconstruct`. With both configured builds
available, run the [native and registered oracle](check.py).

```sh
python3 ports/ffmpeg/mpegvideo/reconstruct/check.py "$stock" "$checked"
```

On M5 Max and Xeon Platinum 8573C, the 6,144 native macroblocks matched across
46,300 callbacks, including order, block, quantizer, plane, byte offset and
stride. H.261, H.263, H.263+, MPEG-4 Part 2, MSMPEG4v2, MSMPEG4v3, WMV2
and FLV each matched stock on a six-frame encode and four decode
configurations. The same binaries also passed the MPEG-1/2 FATE, packet
and IPU comparisons with the archive and co-compiled providers.
