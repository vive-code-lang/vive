/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg chooses each row callback by name. These bindings provide the
 * memory layout and forwards its coefficient table to the Surface workers.
 */
#include <swscale_input_callbacks.h>
#include <swscale_input_rgb.h>

#define SWS_X(name) static void name(uint8_t *dst, const uint8_t *src[4], int width, int32_t *table, void *opq)
#define SWS_X2(name) static void name(uint8_t *u, uint8_t *v, const uint8_t *src[4], int width, int32_t *table, void *opq)

#define SWS_RGB_Y(name, stride, bytes, bgr, big, fp) SWS_Y(name) \
{ swsi_rgb(src, dst, width, stride, bytes, bgr, big, 0, table, 0, fp); }
#define SWS_RGB_UV(name, stride, bytes, bgr, big, pair, fp) SWS_UV(name) \
{ swsi_rgb(src, u, width, stride, bytes, bgr, big, pair, table, 1, fp); \
  swsi_rgb(src, v, width, stride, bytes, bgr, big, pair, table, 2, fp); }
#define SWS_RGB(name, stride, bytes, bgr, big, fp) \
    SWS_RGB_Y(name##ToY_c, stride, bytes, bgr, big, fp) \
    SWS_RGB_UV(name##ToUV_c, stride, bytes, bgr, big, 0, fp) \
    SWS_RGB_UV(name##ToUV_half_c, stride, bytes, bgr, big, 1, fp)

SWS_RGB(rgb24, 3, 1, 0, 0, 0)
SWS_RGB(bgr24, 3, 1, 1, 0, 0)
#define SWS_PACKED16(endian, big) \
    SWS_RGB(rgb48##endian, 6, 2, 0, big, 0) \
    SWS_RGB(bgr48##endian, 6, 2, 1, big, 0) \
    SWS_RGB(rgb64##endian, 8, 2, 0, big, 0) \
    SWS_RGB(bgr64##endian, 8, 2, 1, big, 0)
SWS_PACKED16(LE, 0)
SWS_PACKED16(BE, 1)

/* The original RGB16_32FUNCS table in input.c supplies every packed mask
 * and coefficient shift, including the two native-order 32-bit families. */
#define SWS_ENDIAN_LE 0
#define SWS_ENDIAN_BE 1
#define SWS_ENDIAN_ 0
#define RGB16_32FUNCS(fmt, endian, name, sr, sg, sb, shp, mr, mg, mb, gr, gg, gb, scale) \
    SWS_Y(name##ToY_c) \
    { swsi_bits(src, dst, width, fmt##endian, SWS_ENDIAN_##endian, 0, shp, mr, mg, mb, \
                sr, sg, sb, gr, gg, gb, scale, (const int32_t *)table, 0); } \
    SWS_UV(name##ToUV_c) \
    { swsi_bits(src, u, width, fmt##endian, SWS_ENDIAN_##endian, 0, shp, mr, mg, mb, \
                sr, sg, sb, gr, gg, gb, scale, (const int32_t *)table, 1); \
      swsi_bits(src, v, width, fmt##endian, SWS_ENDIAN_##endian, 0, shp, mr, mg, mb, \
                sr, sg, sb, gr, gg, gb, scale, (const int32_t *)table, 2); } \
    SWS_UV(name##ToUV_half_c) \
    { swsi_bits(src, u, width, fmt##endian, SWS_ENDIAN_##endian, 1, shp, mr, mg, mb, \
                sr, sg, sb, gr, gg, gb, scale, (const int32_t *)table, 1); \
      swsi_bits(src, v, width, fmt##endian, SWS_ENDIAN_##endian, 1, shp, mr, mg, mb, \
                sr, sg, sb, gr, gg, gb, scale, (const int32_t *)table, 2); }

#define SWS_PLANAR(name, bytes, big, skip, depth, fp) \
    SWS_X(name##_to_y) \
    { swsi_matrix_samples(src[2], src[0], src[1], dst, width, bytes, bytes, big, skip, depth, 0, table, 0, fp); } \
    SWS_X2(name##_to_uv) \
    { swsi_matrix_samples(src[2], src[0], src[1], u, width, bytes, bytes, big, skip, depth, 0, table, 1, fp); \
      swsi_matrix_samples(src[2], src[0], src[1], v, width, bytes, bytes, big, skip, depth, 0, table, 2, fp); }
#define SWS_PLANAR_ALPHA(name, bytes, big, left) SWS_X(name##_to_a) \
{ swsi_lane(dst, src[3], width, 1, bytes, 0, 0, bytes, big, 0, 65535, left, 0, 2); }

SWS_PLANAR(planar_rgb, 1, 0, 0, 8, 0)
SWS_PLANAR_ALPHA(planar_rgb, 1, 0, 6)
SWS_UV(gbr24pToUV_half_c)
{
    swsi_matrix_samples(src2, unused0, src, u, width, 1, 1, 0, 0, 8, 1, table, 1, 0);
    swsi_matrix_samples(src2, unused0, src, v, width, 1, 1, 0, 0, 8, 1, table, 2, 0);
}
#define SWS_PLANAR_BITS(bits, endian, big, left) \
    SWS_PLANAR(planar_rgb##bits##endian, 2, big, 0, bits, 0) \
    SWS_PLANAR_ALPHA(planar_rgb##bits##endian, 2, big, left)
#define SWS_GBR(endian, big) \
    SWS_PLANAR(planar_rgb9##endian, 2, big, 0, 9, 0) \
    SWS_PLANAR_BITS(10, endian, big, 4) \
    SWS_PLANAR_BITS(12, endian, big, 2) \
    SWS_PLANAR_BITS(14, endian, big, 0) \
    SWS_PLANAR_BITS(16, endian, big, 0) \
    SWS_PLANAR(msb_planar_rgb10##endian, 2, big, 6, 10, 0) \
    SWS_PLANAR(msb_planar_rgb12##endian, 2, big, 4, 12, 0)
SWS_GBR(le, 0)
SWS_GBR(be, 1)

#define SWS_FLOAT_Y(name, stride, bytes, offset, big) SWS_Y(name) \
{ swsi_float(src + offset, dst, width, stride, bytes, big); }
#define SWS_FLOAT_PLANAR(bits, bytes, endian, big) \
    SWS_PLANAR(planar_rgbf##bits##endian, bytes, big, 0, 16, 1) \
    SWS_X(planar_rgbf##bits##endian##_to_a) { swsi_float(src[3], dst, width, bytes, bytes, big); } \
    SWS_FLOAT_Y(grayf##bits##endian##ToY16_c, bytes, bytes, 0, big) \
    SWS_FLOAT_Y(read_yaf##bits##endian##_gray_c, bytes * 2, bytes, 0, big) \
    SWS_FLOAT_Y(read_yaf##bits##endian##_alpha_c, bytes * 2, bytes, bytes, big)
#define SWS_FLOAT_INPUTS(endian, big) \
    SWS_FLOAT_PLANAR(16, 2, endian, big) \
    SWS_FLOAT_PLANAR(32, 4, endian, big) \
    SWS_RGB(rgbf16##endian, 6, 2, 0, big, 1) \
    SWS_RGB(rgbaf16##endian, 8, 2, 0, big, 1) \
    SWS_FLOAT_Y(rgbaf16##endian##ToA_c, 8, 2, 6, big) \
    SWS_RGB_Y(rgbf32##endian##_to_y_c, 12, 4, 0, big, 1) \
    SWS_RGB_UV(rgbf32##endian##_to_uv_c, 12, 4, 0, big, 0, 1)
SWS_FLOAT_INPUTS(le, 0)
SWS_FLOAT_INPUTS(be, 1)
