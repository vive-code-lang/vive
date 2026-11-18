/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_header_vive.h"
#include "native_cursor.h"

#define VP8_QUANT_OFFSET(group, member, offset) \
    _Static_assert(offsetof(VP8Context, group.member) - offsetof(VP8Context, group) == offset, #group "." #member)
VP8_QUANT_OFFSET(segmentation, enabled, 0);
VP8_QUANT_OFFSET(segmentation, absolute_vals, 1);
VP8_QUANT_OFFSET(segmentation, base_quant, 4);
VP8_QUANT_OFFSET(qmat[0], luma_qmul, 0);
VP8_QUANT_OFFSET(qmat[0], luma_dc_qmul, 4);
VP8_QUANT_OFFSET(qmat[0], chroma_qmul, 8);
VP8_QUANT_OFFSET(quant, yac_qi, 0);
VP8_QUANT_OFFSET(quant, ydc_delta, 4);
VP8_QUANT_OFFSET(quant, y2dc_delta, 8);
VP8_QUANT_OFFSET(quant, y2ac_delta, 12);
VP8_QUANT_OFFSET(quant, uvdc_delta, 16);
VP8_QUANT_OFFSET(quant, uvac_delta, 20);
#undef VP8_QUANT_OFFSET
_Static_assert(sizeof(((VP8Context *)0)->quant) == 24, "native raw quantizers");
_Static_assert(sizeof(((VP8Context *)0)->qmat[0]) == 12, "native quantization matrix");
_Static_assert(VP8_FRAME_NONE == -1 && VP8_FRAME_CURRENT == 0 && VP8_FRAME_PREVIOUS == 1 &&
               VP8_FRAME_GOLDEN == 2 && VP8_FRAME_ALTREF == 3, "VP8 reference enum");

static av_always_inline int vive_vp8_quant_refs(VP8Context *s)
{
    VPXRangeCoder *c = &s->c;
    uint64_t range, progress;
    if (!vive_vp8_native_quant_refs(c->buffer, vive_vp8_span(c), (const uint8_t *)&s->segmentation,
               sizeof(s->segmentation), (uint8_t *)&s->quant, sizeof(s->quant), (uint8_t *)s->qmat,
               sizeof(s->qmat), (uint8_t *)s->sign_bias, sizeof(s->sign_bias), c->high, (int64_t)c->bits + 16,
               c->code_word, s->keyframe, HAVE_BIGENDIAN, &range, &progress))
        return AVERROR_INVALIDDATA;
    vive_vp8_cursor(c, range, progress, 8);
    s->update_golden = (int)((progress >> 8) & 7) - 1;
    s->update_altref = (int)((progress >> 11) & 7) - 1;
    s->update_probabilities = (progress >> 14) & 1;
    s->update_last = (progress >> 15) & 1;
    if (!s->update_probabilities)
        s->prob[1] = s->prob[0];
    return 0;
}
