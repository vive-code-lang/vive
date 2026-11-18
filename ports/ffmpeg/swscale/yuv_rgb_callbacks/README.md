# Unscaled YUV to RGB in libswscale

The public `sws_scale` and `sws_scale_frame` paths use Surface when FFmpeg
selects one of its direct 8-bit YUV420P, YUV422P or YUVA420P writers. The
checked writers produce the stock RGB/BGR24, 48-bit, four-channel, GBRP,
RGB/BGR444/555/565, indexed 8-bit, packed or byte-per-pixel 4-bit, and
monochrome output. They preserve real alpha, the destination channel order,
and FFmpeg's ordered dither. The 48-bit outputs repeat each converted byte
in both halves of a 16-bit channel.

The selected SSSE3 and AArch64 NEON callbacks use their respective fixed-point
arithmetic in Surface. On AArch64, selected NV12 and NV21 conversions read
their interleaved chroma directly for packed RGB/BGR and GBRP destinations.
On LoongArch, LSX writes 16-pixel blocks before using the scalar tables.
LASX also uses fixed-point arithmetic for its supported partial groups. Both
share the checked RGB conversion and keep the original tail widths.
FFmpeg continues to select its scaler and own the input, output and context.
Resizing and other filtered conversion have separate callbacks.

## Color controls and planes

`tables.vive` computes the signed coefficients, lookup-table values and chroma
offsets for each context. The C adapter allocates FFmpeg's table and exposes
its pointers. `sws_getCoefficients` returns a pointer into the permanent
FFmpeg array using the checked index. Changing brightness, contrast,
saturation, full range or the inverse matrix repopulates the same context.

The scalar writers read two packed displacements for each chroma sample from
a four-KiB index appended to eligible contexts’ lookup allocations. One extra
byte records the native byte order for adding packed channel contributions. The monochrome
writer uses the neutral green entry directly. The direct
CPU writers read the prepared signed coefficients and the luma bias in
eighths of a sample. The packed native RGB and standalone player share
`sws_direct_rgb`. GBR, interleaved input and low-bit native conversion reuse
its pixel arithmetic.

A raw slice supplies visible rows, their signed pitches and FFmpeg's documented
16-byte input read allowance. An AVFrame supplies the bounds of its actual
buffers. The adapter uses those bounds when SSSE3 writes a 16-pixel group
or the scalar writer visits the next row. A terminal group that crosses a raw
output boundary is rendered into a small tile and copied through the last
writable byte. Alpha and dither keep their row order when a store overlaps the
next row. A clipped native store that overlaps a later source load contributes
its value to that load without writing past the destination.

When a source plane overlaps a destination, several outputs share memory, or
successive output rows overlap, Surface reads and writes the original bytes
in the order of the selected writer. The scalar writer interleaves two rows
around each shared chroma sample. The vector writers capture the active
lanes before publishing a block. The host supplies the plane addresses and
strides, and Surface computes each pixel and dither value.

## Replay

Build with the combined port or configure FFmpeg with
`--enable-libvive-swscale-yuv-rgb` and its generated provider archive. Apply the shared
`swscale/frame-backing.patch` prerequisite in a standalone build. The checks
compare whole AVFrame allocations, visible raw pixels, slice return values,
color controls and prepared tables with a separately linked stock process.
A protected-page check compares tightly allocated slices with a padded stock
reference and reports where stock touched the protected page. The frame check
accepts `--runner` for a cross-built client, and exercises LSX separately on
a LoongArch build.

```sh
python3 ports/ffmpeg/swscale/yuv_rgb_callbacks/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
python3 ports/ffmpeg/swscale/yuv_rgb_callbacks/check_bounds.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
python3 ports/ffmpeg/swscale/yuv_rgb_callbacks/check_tables.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```
