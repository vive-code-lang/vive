/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "j2kp_adapter.h"
#include "libavutil/avassert.h"

typedef struct J2KPParserInput {
    ParseContext *pc;
    const uint8_t *buf;
    int size;
} J2KPParserInput;

bool ff_j2kp_combine(uint64_t handle, uint64_t boundary, uint64_t state, uint64_t *failed, uint64_t *size, uint64_t *after)
{
    J2KPParserInput *input = (J2KPParserInput *)(uintptr_t)handle;
    input->pc->state64 = state;
    *failed = ff_combine_frame(input->pc, (int)boundary, &input->buf, &input->size) < 0;
    *size = input->size;
    *after = input->pc->state64;
    return true;
}

static int jpeg2000_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                          const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    JPEG2000ParserContext *m = s->priv_data;
    J2KPParserInput input = { &m->pc, buf, size };
    uint64_t state, read, skip, flags, next, emit;
    uint64_t prior = m->pc.frame_start_found | (m->ft << 1) | (m->fheader_read << 3) |
                     (m->read_tp << 7) | (m->in_codestream << 11) | (m->skipped_codestream << 12);
    av_assert0(vive_j2kp_parse(buf, size, m->pc.state64, m->bytes_read, m->skip_bytes, prior,
                              !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES), (uintptr_t)&input,
                              &state, &read, &skip, &flags, &next, &emit));
    m->pc.state64 = state;
    m->bytes_read = read;
    m->skip_bytes = skip;
    m->pc.frame_start_found = flags & 1;
    m->ft = (flags >> 1) & 3;
    m->fheader_read = (flags >> 3) & 15;
    m->read_tp = (flags >> 7) & 15;
    m->in_codestream = (flags >> 11) & 1;
    m->skipped_codestream = (flags >> 12) & 1;
    *out = emit ? input.buf : NULL;
    *out_size = emit ? input.size : 0;
    return (int)next;
}
