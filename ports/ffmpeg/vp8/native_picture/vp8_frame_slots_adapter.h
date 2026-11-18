/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_picture_vive.h"

typedef struct ViveVP8FrameSlots {
    uint64_t plan, next;
} ViveVP8FrameSlots;

static uint32_t vive_vp8_slot_ids(const VP8Context *s, VP8Frame *const refs[4])
{
    uint32_t ids = 0;
    for (unsigned i = 0; i < 4; i++)
        ids |= (uint32_t)(refs[i] ? refs[i] - s->frames : 255) << (8*i);
    return ids;
}

static ViveVP8FrameSlots vive_vp8_picture_slots(const VP8Context *s, const AVCodecContext *avctx)
{
    ViveVP8FrameSlots result;
    av_assert0(vive_vp8_native_frame_slots(vive_vp8_slot_ids(s, s->framep), s->keyframe,
                                          s->update_last, s->update_golden, s->update_altref,
                                          avctx->skip_frame, avctx->skip_loop_filter, s->filter.level,
                                          &result.plan, &result.next));
    return result;
}

static void vive_vp8_publish_slots(VP8Context *s, uint64_t next)
{
    for (unsigned i = 0; i < 4; i++) {
        unsigned slot = (next >> (8*i)) & 255;
        s->next_framep[i] = slot == 255 ? NULL : &s->frames[slot];
    }
}
