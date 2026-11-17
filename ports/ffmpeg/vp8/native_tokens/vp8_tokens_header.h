/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "native_cursor.h"
#include "vp8_tokens.h"

static av_always_inline void vive_vp8_mb_mode(VP8Context *s, const VP8mvbounds *bounds,
                                               VP8Macroblock *mb, int mb_x, int mb_y, uint8_t *segment,
                                               const uint8_t *previous, int layout)
{
    VPXRangeCoder *c = &s->c;
    uint8_t *top = layout ? mb->intra4x4_pred_mode_top : s->intra4x4_pred_mode_top + 4 * mb_x;
    const uint32_t top_word = layout ? AV_RL32((mb - s->mb_width - 1)->intra4x4_pred_mode_top) : 0;
    const uint32_t flags = !!s->segmentation.update_map | !!s->segmentation.enabled << 1 |
                           !!s->mbskip_enabled << 2 | !!s->keyframe << 3 | !!layout << 4;
    const uint32_t probabilities = s->prob->mbskip | (uint32_t)s->prob->intra << 8 |
                                   (uint32_t)s->prob->last << 16 | (uint32_t)s->prob->golden << 24;
    uint64_t range, progress;
    if (!vive_vp8_native_mb_header(c->buffer, vive_vp8_span(c), mb->intra4x4_pred_mode_mb, 16,
                                  top, 4, s->intra4x4_pred_mode_left, 4, c->high, (int64_t)c->bits + 16,
                                  c->code_word, flags, *segment, previous ? *previous : *segment, top_word,
                                  AV_RL24(s->prob->segmentid), probabilities, AV_RL32(s->prob->pred16x16),
                                  AV_RL24(s->prob->pred8x8c), &range, &progress)) {
        c->end_reached = 11;
        mb->skip = 1;
        mb->mode = mb->chroma_pred_mode = DC_PRED8x8;
        mb->ref_frame = VP8_FRAME_CURRENT;
        return;
    }
    vive_vp8_cursor(c, range, progress, 17);
    mb->segment = *segment = (progress >> 8) & 255;
    mb->skip = (progress >> 16) & 1;
    mb->ref_frame = (progress >> 17) & 3;
    if (mb->ref_frame == VP8_FRAME_CURRENT) {
        mb->mode = (progress >> 19) & 7;
        mb->chroma_pred_mode = (progress >> 22) & 3;
        if ((progress >> 24) & 1) {
            mb->partitioning = VP8_SPLITMVMODE_NONE;
            AV_ZERO32(&mb->bmv[0]);
        }
    } else {
        s->ref_count[mb->ref_frame - 1]++;
        vp8_decode_mvs(s, bounds, mb, mb_x, mb_y, layout);
    }
}
