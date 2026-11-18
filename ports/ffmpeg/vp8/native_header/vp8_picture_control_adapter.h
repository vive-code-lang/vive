/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_header_vive.h"
#include "native_cursor.h"

#include "vp8_control_layout.h"

static av_always_inline int vive_vp8_picture_control(VP8Context *s)
{
    VPXRangeCoder *c = &s->c;
    uint64_t range, progress;
    if (!vive_vp8_native_picture_control(c->buffer, vive_vp8_span(c), (uint8_t *)&s->segmentation,
               sizeof(s->segmentation), s->prob->segmentid, sizeof(s->prob->segmentid),
               (uint8_t *)&s->filter, sizeof(s->filter), (uint8_t *)&s->lf_delta, sizeof(s->lf_delta),
               c->high, (int64_t)c->bits + 16, c->code_word, &range, &progress))
        return AVERROR_INVALIDDATA;
    vive_vp8_cursor(c, range, progress, 0);
    return 0;
}
