/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 pixel-input ABI. The input callbacks supply row pointers,
 * widths and wire layouts; unpack.vive performs sample extraction.
 */
#include <vive_swscale_input.h>

#define SWS_Y(name) static void name(uint8_t *dst, const uint8_t *src, \
    const uint8_t *unused1, const uint8_t *unused2, int width, uint32_t *table, void *opq)
#define SWS_UV(name) static void name(uint8_t *u, uint8_t *v, const uint8_t *unused0, \
    const uint8_t *src, const uint8_t *src2, int width, uint32_t *table, void *opq)

static void swsi_lane(uint8_t *dst, const uint8_t *src, int width, unsigned group,
                      unsigned stride, unsigned offset, unsigned step, unsigned bytes, int big,
                      unsigned shift, unsigned mask, unsigned left, unsigned repeat, unsigned out)
{
    size_t last = width ? (size_t)width - 1 : 0;
    size_t extent = width ? last / group * stride + offset + last % group * step + bytes : 0;
    av_assert0(vive_sws_input_lane(src, extent, dst, (size_t)width * out,
                                  width, group, stride, offset, step, bytes, big,
                                  shift, mask, left, repeat, out, HAVE_BIGENDIAN));
}

#define SWS_BYTE_Y(name, stride, at) SWS_Y(name) \
{ swsi_lane(dst, src, width, 1, stride, at, 0, 1, 0, 0, 255, 0, 0, 1); }
#define SWS_BYTE_UV(name, stride, ui, vi) SWS_UV(name) \
{ swsi_lane(u, src, width, 1, stride, ui, 0, 1, 0, 0, 255, 0, 0, 1); \
  swsi_lane(v, src, width, 1, stride, vi, 0, 1, 0, 0, 255, 0, 0, 1); }
#define SWS_WORD_Y(name, stride, at, big, sh) SWS_Y(name) \
{ swsi_lane(dst, src, width, 1, stride, at, 0, 2, big, sh, 65535, 0, 0, 2); }
#define SWS_WORD_UV(name, other, stride, ui, vi, big, sh) SWS_UV(name) \
{ swsi_lane(u, src, width, 1, stride, ui, 0, 2, big, sh, 65535, 0, 0, 2); \
  swsi_lane(v, other, width, 1, stride, vi, 0, 2, big, sh, 65535, 0, 0, 2); }

SWS_BYTE_Y(yuy2ToY_c, 2, 0)
SWS_BYTE_UV(yuy2ToUV_c, 4, 1, 3)
SWS_BYTE_UV(yvy2ToUV_c, 4, 3, 1)
SWS_BYTE_Y(uyvyToY_c, 2, 1)
SWS_BYTE_UV(uyvyToUV_c, 4, 0, 2)
SWS_BYTE_UV(uyyvyyToUV_c, 6, 0, 3)
SWS_Y(uyyvyyToY_c)
{ swsi_lane(dst, src, width, 2, 3, 1, 1, 1, 0, 0, 255, 0, 0, 1); }
SWS_BYTE_Y(read_vuyx_Y_c, 4, 2)
SWS_BYTE_Y(read_vuya_A_c, 4, 3)
SWS_BYTE_UV(read_vuyx_UV_c, 4, 1, 0)
SWS_BYTE_Y(read_ayuv_Y_c, 4, 1)
SWS_BYTE_Y(read_ayuv_A_c, 4, 0)
SWS_BYTE_UV(read_ayuv_UV_c, 4, 2, 3)
SWS_BYTE_UV(read_uyva_UV_c, 4, 0, 2)
SWS_BYTE_Y(vyuToY_c, 3, 1)
SWS_BYTE_UV(vyuToUV_c, 3, 2, 0)
SWS_BYTE_UV(nv12ToUV_c, 2, 0, 1)
SWS_BYTE_UV(nv21ToUV_c, 2, 1, 0)

#define SWS_INPUT_WORDS(suffix, big) \
    SWS_WORD_Y(rgba64##suffix##ToA_c, 8, 6, big, 0) \
    SWS_WORD_Y(read_ya16##suffix##_gray_c, 4, 0, big, 0) \
    SWS_WORD_Y(read_ya16##suffix##_alpha_c, 4, 2, big, 0) \
    SWS_WORD_Y(read_ayuv64##suffix##_Y_c, 8, 2, big, 0) \
    SWS_WORD_Y(read_ayuv64##suffix##_A_c, 8, 0, big, 0) \
    SWS_WORD_UV(read_ayuv64##suffix##_UV_c, src, 8, 4, 6, big, 0) \
    SWS_WORD_UV(read_xv48##suffix##_UV_c, src, 8, 0, 4, big, 0) \
    SWS_WORD_Y(read_xv36##suffix##_Y_c, 8, 2, big, 4) \
    SWS_WORD_UV(read_xv36##suffix##_UV_c, src, 8, 0, 4, big, 4)
SWS_INPUT_WORDS(le, 0)
SWS_INPUT_WORDS(be, 1)
SWS_WORD_Y(bswap16Y_c, 2, 0, !HAVE_BIGENDIAN, 0)
SWS_WORD_UV(bswap16UV_c, src2, 2, 0, 0, !HAVE_BIGENDIAN, 0)
#define SWS_INPUT_P01X(name, endian, big, sh) \
    SWS_WORD_Y(name##endian##ToY_c, 2, 0, big, sh) \
    SWS_WORD_UV(name##endian##ToUV_c, src, 4, 0, 2, big, sh)
#define SWS_INPUT_HIGH(endian, big) \
    SWS_INPUT_P01X(nv20, endian, big, 0) \
    SWS_INPUT_P01X(p010, endian, big, 6) \
    SWS_INPUT_P01X(p012, endian, big, 4) \
    SWS_WORD_UV(p016##endian##ToUV_c, src, 4, 0, 2, big, 0) \
    SWS_WORD_Y(shf16_10##endian##ToY_c, 2, 0, big, 6) \
    SWS_WORD_UV(shf16_10##endian##ToUV_c, src2, 2, 0, 0, big, 6) \
    SWS_WORD_Y(shf16_12##endian##ToY_c, 2, 0, big, 4) \
    SWS_WORD_UV(shf16_12##endian##ToUV_c, src2, 2, 0, 0, big, 4)
SWS_INPUT_HIGH(LE, 0)
SWS_INPUT_HIGH(BE, 1)
#define SWS_INPUT_Y21(bits, sh) \
    SWS_WORD_Y(y2##bits##le_Y_c, 4, 0, 0, sh) \
    SWS_WORD_UV(y2##bits##le_UV_c, src, 8, 2, 6, 0, sh)
SWS_INPUT_Y21(10, 6)
SWS_INPUT_Y21(12, 4)
SWS_INPUT_Y21(16, 0)

#define SWS_INPUT_30(fmt, ys, us, vs) \
    SWS_Y(read_##fmt##_Y_c) \
    { swsi_lane(dst, src, width, 1, 4, 0, 0, 4, 0, ys, 1023, 0, 0, 2); } \
    SWS_UV(read_##fmt##_UV_c) \
    { swsi_lane(u, src, width, 1, 4, 0, 0, 4, 0, us, 1023, 0, 0, 2); \
      swsi_lane(v, src, width, 1, 4, 0, 0, 4, 0, vs, 1023, 0, 0, 2); }
SWS_INPUT_30(v30xle, 12, 2, 22)
SWS_INPUT_30(xv30le, 10, 0, 20)
SWS_Y(abgrToA_c)
{ swsi_lane(dst, src, width, 1, 4, 0, 0, 1, 0, 0, 255, 6, 2, 2); }
SWS_Y(rgbaToA_c)
{ swsi_lane(dst, src, width, 1, 4, 3, 0, 1, 0, 0, 255, 6, 2, 2); }

static void swsi_palette(uint8_t *dst, const uint8_t *src, int width, uint32_t *table, int channel)
{
    av_assert0(vive_sws_input_palette(src, width, (uint8_t *)table, 256 * sizeof(*table),
                                     dst, (size_t)width * 2, channel, HAVE_BIGENDIAN));
}
SWS_Y(palToY_c) { swsi_palette(dst, src, width, table, 0); }
SWS_Y(palToA_c) { swsi_palette(dst, src, width, table, 3); }
SWS_UV(palToUV_c) { swsi_palette(u, src, width, table, 1); swsi_palette(v, src, width, table, 2); }

static void swsi_mono(uint8_t *dst, const uint8_t *src, int width, int invert)
{
    /* input.c expands complete source bytes plus its final edge samples.
     * frame.h documents the readable padding on scaler inputs. */
    size_t bytes = ((size_t)width + 7) / 8;
    size_t edge = bytes & 7;
    size_t samples = 8 * bytes + edge;
    av_assert0(vive_sws_input_mono(src, bytes + !!edge, dst, samples * 2,
                                  samples, invert, HAVE_BIGENDIAN));
}
SWS_Y(monowhite2Y_c) { swsi_mono(dst, src, width, 1); }
SWS_Y(monoblack2Y_c) { swsi_mono(dst, src, width, 0); }
