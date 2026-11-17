/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RANGE_DISPATCH_H
#define VIVE_SWS_RANGE_DISPATCH_H
#include <stdbool.h>
#include <stdint.h>

enum ViveRangeArithmetic {
    VIVE_RANGE_PORTABLE,
    VIVE_RANGE_SIGNED_NARROW,
    VIVE_RANGE_SIGNED_MULTIPLIER_AND_NARROW
};

void ff_vive_sws_range_row(void *dst, int width, int bytes, int group,
                          uint32_t coefficient, int64_t offset, bool expand,
                          enum ViveRangeArithmetic arithmetic);

/* FFmpeg's selected callback defines the written group size and narrowing.
 * The host compiler chooses the instructions for the checked worker. */
#define VIVE_RANGE_CALLBACKS(tag, bytes, group, to, from) \
static void tag##_y_to(int16_t *dst, int w, uint32_t c, int64_t o) \
{ ff_vive_sws_range_row(dst, w, bytes, group, c, o, true, to); } \
static void tag##_y_from(int16_t *dst, int w, uint32_t c, int64_t o) \
{ ff_vive_sws_range_row(dst, w, bytes, group, c, o, false, from); } \
static void tag##_uv_to(int16_t *u, int16_t *v, int w, uint32_t c, int64_t o) \
{ tag##_y_to(u, w, c, o); tag##_y_to(v, w, c, o); } \
static void tag##_uv_from(int16_t *u, int16_t *v, int w, uint32_t c, int64_t o) \
{ tag##_y_from(u, w, c, o); tag##_y_from(v, w, c, o); }

#define VIVE_RANGE_BIND(c, tag) do { \
    (c)->lumConvertRange = (c)->opts.src_range ? tag##_y_from : tag##_y_to; \
    (c)->chrConvertRange = (c)->opts.src_range ? tag##_uv_from : tag##_uv_to; \
} while (0)
#endif
