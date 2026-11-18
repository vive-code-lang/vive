/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_header_vive.h"
#include "native_cursor.h"

static av_always_inline int vive_vp8_reset_entropy(VP8Context *s)
{
    return vive_vp8_native_entropy_reset(&s->prob->token[0][0][0][0], sizeof(s->prob->token),
               s->prob->pred16x16, sizeof(s->prob->pred16x16), s->prob->pred8x8c, sizeof(s->prob->pred8x8c),
               &s->prob->mvc[0][0], sizeof(s->prob->mvc)) ? 0 : AVERROR_INVALIDDATA;
}

static av_always_inline uint32_t vive_vp8_entropy_fields(VP8Context *s)
{
    return s->prob->mbskip | (uint32_t)s->prob->intra << 8 |
           (uint32_t)s->prob->last << 16 | (uint32_t)s->prob->golden << 24;
}

static av_always_inline int vive_vp8_update_entropy(VP8Context *s)
{
    VPXRangeCoder *c = &s->c;
    uint64_t range, progress;
    uint32_t fields;
    if (!vive_vp8_native_entropy(c->buffer, vive_vp8_span(c), &s->prob->token[0][0][0][0], sizeof(s->prob->token),
               s->prob->pred16x16, sizeof(s->prob->pred16x16), s->prob->pred8x8c, sizeof(s->prob->pred8x8c),
               &s->prob->mvc[0][0], sizeof(s->prob->mvc), c->high, (int64_t)c->bits + 16, c->code_word,
               s->keyframe, vive_vp8_entropy_fields(s), &range, &progress))
        return AVERROR_INVALIDDATA;
    vive_vp8_cursor(c, range, progress, 33);
    fields = progress >> 8;
    s->prob->mbskip = fields;
    s->prob->intra  = fields >> 8;
    s->prob->last   = fields >> 16;
    s->prob->golden = fields >> 24;
    s->mbskip_enabled = (progress >> 40) & 1;
    return 0;
}
