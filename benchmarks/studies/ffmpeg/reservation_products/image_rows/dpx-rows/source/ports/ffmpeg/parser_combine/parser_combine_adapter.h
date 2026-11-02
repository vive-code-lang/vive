/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "parser_combine_vive.h"

#include VIVE_PARSER_FRAME_LOCAL

static av_noinline int combine_saved(ParseContext *pc, int next, const uint8_t **buf,
                           int *buf_size)
{
    const unsigned padding = AV_INPUT_BUFFER_PADDING_SIZE;
    struct vive_parser_join_plan_result plan;
    size_t input_size = (size_t)*buf_size + padding;
    uint8_t *storage;

    if (pc->overread) {
        struct vive_parser_carry_result carry =
            vive_parser_carry(pc->buffer, pc->buffer_size, pc->index,
                              pc->overread_index, pc->overread);
        if (!carry.ok)
            return AVERROR(EINVAL);
        pc->index = carry.out_end;
        pc->overread_index = carry.out_after;
        pc->overread = 0;
    }

    plan = vive_parser_join_plan(pc->index, next, *buf_size, padding);
    if (!plan.ok)
        return AVERROR(EINVAL);
    pc->last_index = pc->index;
    if (plan.out_action != 1)
        *buf_size = pc->overread_index = plan.out_length;
    if (!plan.out_action)
        return 0;

    size_t need = plan.out_need > INT_MAX ? SIZE_MAX : plan.out_need;
    storage = need <= pc->buffer_size ? pc->buffer :
              av_fast_realloc(pc->buffer, &pc->buffer_size, need);
    if (!storage) {
        av_log(NULL, AV_LOG_ERROR, "Failed to reallocate parser buffer to %"PRIu64"\n",
               (uint64_t)plan.out_need);
        pc->index = 0;
        if (plan.out_action == 2)
            *buf_size = pc->overread_index = 0;
        return AVERROR(ENOMEM);
    }
    pc->buffer = storage;
    if (!vive_parser_append(*buf, input_size, storage, pc->buffer_size, pc->index,
                            plan.out_copy, plan.out_action == 1 ? padding : 0))
        return AVERROR(EINVAL);
    if (plan.out_action == 1) {
        pc->index = plan.out_length;
        return -1;
    }

    pc->index = 0;
    *buf = storage;
    if ((uint64_t)pc->last_index > plan.out_length) {
        struct vive_parser_overread_result tail;
        pc->overread = pc->last_index - plan.out_length;
        tail = vive_parser_overread(storage, pc->buffer_size, pc->last_index,
                                    pc->overread, pc->state, pc->state64);
        if (!tail.ok)
            return AVERROR(EINVAL);
        pc->state = tail.out_short;
        pc->state64 = tail.out_long;
    }
    return 0;
}


static inline int combine_checked(ParseContext *pc, int next, const uint8_t **buf,
                                  int *buf_size)
{
    if (!pc->index && !pc->overread) {
        struct vive_parser_borrow_result frame = vive_parser_borrow(next, *buf_size);
        if (frame.ok) {
            pc->last_index = 0;
            *buf_size = pc->overread_index = frame.out_length;
            return 0;
        }
    }
    return combine_saved(pc, next, buf, buf_size);
}
