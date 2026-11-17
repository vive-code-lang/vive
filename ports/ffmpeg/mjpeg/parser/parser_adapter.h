/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_parser.h"
#include "libavutil/avassert.h"

typedef struct {
    MJPEGParserContext *m;
    const uint8_t *data;
    int size;
} ViveJpegParse;

bool ff_vive_jpeg_parser_commit(uint64_t job, uint64_t state, uint64_t active, uint64_t pending)
{
    MJPEGParserContext *m = ((ViveJpegParse *)(uintptr_t)job)->m;
    m->pc.state = state;
    m->pc.frame_start_found = active;
    m->size = pending;
    return true;
}

bool ff_vive_jpeg_parser_combine(uint64_t job, uint64_t next, uint64_t *code, uint64_t *bytes)
{
    ViveJpegParse *p = (void *)(uintptr_t)job;
    *code = ff_combine_frame(&p->m->pc, (int)next, &p->data, &p->size);
    *bytes = p->size;
    return true;
}

static int jpeg_parse(AVCodecParserContext *parser, AVCodecContext *avctx,
                      const uint8_t **output, int *output_size, const uint8_t *data, int size)
{
    MJPEGParserContext *m = parser->priv_data;
    ViveJpegParse p = { m, data, size };
    uint64_t consumed, publish;
    av_assert0(vive_jpeg_parser_parse(data, size, (uintptr_t)&p, parser->flags & PARSER_FLAG_COMPLETE_FRAMES,
                                     m->pc.state, m->pc.frame_start_found, (int64_t)m->size,
                                     &consumed, &publish));
    *output = publish ? p.data : NULL;
    *output_size = publish ? p.size : 0;
    return (int)consumed;
}
