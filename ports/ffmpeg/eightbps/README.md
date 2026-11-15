# QuickTime 8BPS decoder

Enable `--enable-libvive-eightbps` to select Vive through FFmpeg's existing QuickTime 8BPS decoder registration. Vive selects the indexed, RGB or RGBA layout, reads the compressed plane lengths and expands PackBits rows. FFmpeg supplies reference-counted packets, frames, palettes and writable storage. When the packet and destination share an allocation, the decoder reads the live bytes, so earlier output can affect subsequent input exactly as in the original.

To compare two FFmpeg 8.1.1 builds, use the upstream `8bps/full9iron-partial.mov` sample.

```sh
python3 ports/ffmpeg/eightbps/check.py --stock /path/to/stock --selected /path/to/selected --sample /path/to/full9iron-partial.mov
```

The registered cases cover retained frames and packets, custom allocators, positive and negative row strides, shared storage and unsupported depths. Three cropped-reference cases expose a difference in upstream FFmpeg. The checked decoder refuses a store outside the declared AVBufferRef. When the physical buffer ends at a protected page, the original faults and the checked decoder returns its partial result.

Both the release archive and Git distributions produced the same 12 RGB24 frames through a file and through stdin. Changing a single checked repeat value altered 475,642 of 3,110,400 RGB bytes on each route. The selected package coexists with the MACE decoder. [Qualification record](qualification.json)
