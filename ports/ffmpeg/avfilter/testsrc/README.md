# Synthetic video sources

`--enable-libvive-testsrc-colors` selects a common Surface activation path for the 16 registrations in FFmpeg’s `vsrc_testsrc.c`. It handles demand, EOF by duration, frame caching, reset after a command, timestamps and ownership through a failed transfer. `color` and `nullsrc` retain FFmpeg’s solid-fill and uninitialized-frame semantics. [Source controller](source.vive)

| Pattern | Source |
| --- | --- |
| Moving RGB bars, circle and seven-segment timestamps | [testsrc](classic.vive) |
| Gradients, clocks, noise, bouncing square, text and subsampled rectangle positions | [testsrc2](motion.vive) |
| Packed, semiplanar and planar RGB and YUV ramps | [Ramp geometry and stores](ramps.vive) |
| PAL and SMPTE SD/HD color bars | [Bar layouts and clipping](bars.vive) |
| Hald color tables, reference and skin-tone charts, and color spectrum | [Pattern samples](patterns.vive) |
| Animated zone-plate phase and lookup table | [Zone plate](zoneplate.vive) |
| All 24-bit RGB and YUV colors | [Rows](rows.vive) · [AllRGB frame](allrgb.vive) |

The adapter borrows AVFrame planes with their independent signed pitches. FFmpeg supplies frame allocation, format negotiation, drawing primitives and VGA glyphs. For packed RGB444/555/565, `rgbtestsrc` uses the component bit fields directly. Pinned FFmpeg aborts during configuration when `ff_fill_rgba_map` interprets these overlapping bit fields as byte positions. A one-pixel-wide `zoneplate` also avoids the stock division by zero in its horizontal frequency coefficient.

Build stock and checked FFmpeg with these filters enabled. Run `python3 ports/ffmpeg/avfilter/testsrc/pattern_check.py STOCK/ffmpeg CHECKED/ffmpeg` to compare generated frames and packet timelines. The [AVFrame fixture](registered.c) exercises negative pitch, held frames and the 4096-by-4096 color sources. The [failure fixture](allrgb_faults.c) covers demand, cache reset, allocation and clone failure, EOF and downstream refusal. Earlier AllRGB qualification is retained in [the Linux report](qualification-linux.json).
