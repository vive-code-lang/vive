# VVC SAO coding tree units

The [Surface controller](ctu.vive) chooses how to filter each component of a VVC coding tree unit (CTU). A slice, tile, subpicture or virtual boundary can prevent reads across an edge. The controller computes those exclusions and selects band filtering, edge filtering, border repair, or no filtering. A signalled virtual boundary inside a CTU restores the affected two rows or columns.

VVC saves the top edge of the current CTU and finishes the preceding row before filtering. The [pixel operations](pixels.vive) populate the saved edges and build a halo from those original samples. HEVC and VVC share the byte transfers and edge-cache layout. FFmpeg supplies the frame, parameter sets, scratch buffers and installed DSP table. The [VVC DSP provider](../vvc_sao/) supplies the Surface kernels for that table.

To compare the registered VVC decoder against the official FATE references, use the pinned FFmpeg archive and samples directory.

```sh
python3 ports/ffmpeg/h26x/vvc_sao_control/build.py vive --out /tmp/vvc-control --archive "$FFMPEG_ARCHIVE"
make -C /tmp/vvc-control/vive SAMPLES="$FATE_SAMPLES" fate-vvc
```

The [direct oracle](check_pixels.c) compares the original FFmpeg functions with the Surface controller on matched frame state. It varies CTU traversal, pitch sign, bit depth, chroma layout, slice and tile maps, subpictures, and virtual boundaries. Pass a configured stock FFmpeg VVC build to compile its original callbacks.

```sh
make -C "$STOCK" -f Makefile -f "$PWD/ports/ffmpeg/h26x/vvc_sao_control/client.mk" \
  VIVE_VVC_SAO_LIBRARY=/tmp/vvc-control/link/libvive_vvc_sao_control.a vvc-sao-ctu-check
"$STOCK/vvc-sao-ctu-check"
```
