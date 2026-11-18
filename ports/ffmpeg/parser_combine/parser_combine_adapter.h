/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "parser_combine_vive.h"
#include "value-results/vive_parser_combine.h"
#include "value-results/vive_parser_tail.h"

typedef struct {
    ParseContext *pc;
    const uint8_t *input;
    size_t extent;
} FFViveParserCombineCall;

bool ff_vive_parser_restore(uint64_t job, uint64_t from, uint64_t to, uint64_t n)
{
    ParseContext *pc = ((FFViveParserCombineCall *)(uintptr_t)job)->pc;
    return vive_parser_carry(pc->buffer, pc->buffer_size, from, to, n);
}

bool ff_vive_parser_reserve(uint64_t job, uint64_t need)
{
    ParseContext *pc = ((FFViveParserCombineCall *)(uintptr_t)job)->pc;
    uint8_t *p = av_fast_realloc(pc->buffer, &pc->buffer_size, need > INT_MAX ? SIZE_MAX : (size_t)need);
    if (!p) {
        av_log(NULL, AV_LOG_ERROR, "Failed to reallocate parser buffer to %"PRIu64"\n", need);
        return false;
    }
    pc->buffer = p;
    return true;
}

bool ff_vive_parser_append(uint64_t job, uint64_t at, uint64_t copy, uint64_t padding)
{
    FFViveParserCombineCall *call = (FFViveParserCombineCall *)(uintptr_t)job;
    return vive_parser_append(call->input, call->extent, call->pc->buffer, call->pc->buffer_size,
                              at, copy, padding);
}

bool ff_vive_parser_tail(uint64_t job, uint64_t end, uint64_t count, uint64_t short_state,
                         uint64_t long_state, uint64_t *folded, uint64_t *folded64)
{
    ParseContext *pc = ((FFViveParserCombineCall *)(uintptr_t)job)->pc;
    struct vive_parser_tail_result tail =
        vive_parser_tail(pc->buffer, pc->buffer_size, end, count, short_state, long_state);
    if (tail.ok) {
        *folded = tail.out_state;
        *folded64 = tail.out_state64;
    }
    return tail.ok;
}

static inline void parser_trace(const ParseContext *pc, int next, const uint8_t *buf)
{
    if (pc->overread) {
        ff_dlog(NULL, "overread %d, state:%"PRIX32" next:%d index:%d o_index:%d\n",
                pc->overread, pc->state, next, pc->index, pc->overread_index);
        ff_dlog(NULL, "%X %X %X %X\n", buf[0], buf[1], buf[2], buf[3]);
    }
}

static int combine_checked(ParseContext *pc, int next, const uint8_t **buf, int *buf_size)
{
    FFViveParserCombineCall call = {pc, *buf, (size_t)*buf_size + AV_INPUT_BUFFER_PADDING_SIZE};
    parser_trace(pc, next, *buf);
    struct vive_parser_combine_result s = vive_parser_combine((uintptr_t)&call, next, *buf_size,
        pc->index, pc->last_index, pc->overread_index, pc->overread, pc->state, pc->state64,
        AV_INPUT_BUFFER_PADDING_SIZE);
    static const int status[] = {0, -1, AVERROR(EINVAL), AVERROR(ENOMEM), 0};
    if (!s.ok)
        return AVERROR(EINVAL);
    pc->index = s.out_index;
    pc->last_index = s.out_last;
    pc->overread_index = s.out_start;
    pc->overread = s.out_overread;
    pc->state = s.out_state;
    pc->state64 = s.out_state64;
    *buf_size = s.out_length;
    if (s.out_route == 4)
        *buf = pc->buffer;
    if (!status[s.out_route])
        parser_trace(pc, 0, *buf);
    return status[s.out_route];
}
