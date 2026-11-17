/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "native_cursor.h"
#include "vp8_tokens.h"

static av_always_inline uint64_t vive_vp8_edge(const VP8Macroblock *edge)
{
    return (uint16_t)edge->mv.x | (uint64_t)(uint16_t)edge->mv.y << 16 |
           (uint64_t)edge->ref_frame << 32 | (uint64_t)edge->mode << 40;
}

static av_always_inline void vive_vp8_inter_modes(VPXRangeCoder *r, const VP8Context *s,
                                                   const VP8mvbounds *bounds, VP8Macroblock *mb,
                                                   const VP8Macroblock *top, const VP8Macroblock *left,
                                                   const VP8Macroblock *corner)
{
    uint64_t range, progress;
    uint32_t vector;
    if (!vive_vp8_native_inter_mvs(r->buffer, vive_vp8_span(r), &s->prob->mvc[0][0], 38,
                                  (const uint8_t *)s->sign_bias, sizeof(s->sign_bias),
                                  (const uint8_t *)top->bmv, sizeof(top->bmv),
                                  (const uint8_t *)left->bmv, sizeof(left->bmv),
                                  (uint8_t *)mb->bmv, sizeof(mb->bmv), r->high, (int64_t)r->bits + 16,
                                  r->code_word, mb->ref_frame, vive_vp8_edge(top), vive_vp8_edge(left),
                                  vive_vp8_edge(corner), top->partitioning, left->partitioning,
                                  bounds->mv_min.x, bounds->mv_max.x, bounds->mv_min.y, bounds->mv_max.y,
                                  HAVE_BIGENDIAN, &range, &progress)) {
        r->end_reached = 11;
        mb->mode = VP8_MVMODE_ZERO;
        mb->partitioning = VP8_SPLITMVMODE_NONE;
        AV_ZERO32(&mb->mv);
        mb->bmv[0] = mb->mv;
        return;
    }
    vive_vp8_cursor(r, range, progress, 38);
    mb->mode = (progress >> 8) & 7;
    mb->partitioning = (progress >> 11) & 7;
    vector = progress >> 14;
    mb->mv.x = (int16_t)vector;
    mb->mv.y = (int16_t)(vector >> 16);
}
