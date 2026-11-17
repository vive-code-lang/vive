/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg TAK parser, copyright 2012 Michael Niedermayer. */
#include "tak_parser.h"

typedef struct TAKParseContext {
    ParseContext pc;
    TAKStreamInfo info;
    uint64_t cursor, started;
} TAKParseContext;

typedef struct TAKParseCall {
    AVCodecParserContext *s;
    AVCodecContext *avctx;
    TAKParseContext *t;
    const uint8_t *in, *out;
    int size, out_size;
} TAKParseCall;

bool ff_vive_tak_append(uint64_t ctx, uint64_t offset, uint64_t amount,
                        uint64_t *code, uint64_t *used, uint64_t *buffered)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    const uint8_t *input = j->in + offset;
    int size = amount;
    *code = (int64_t)ff_combine_frame(&j->t->pc, END_NOT_FOUND, &input, &size);
    *used = size;
    *buffered = j->t->pc.index;
    return true;
}

bool ff_vive_tak_candidate(uint64_t ctx, uint64_t at, uint64_t needed,
                           uint64_t *next, uint64_t *found)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    return vive_tak_sync(j->t->pc.buffer, j->t->pc.index, at, needed, next, found);
}

bool ff_vive_tak_probe_header(uint64_t ctx, uint64_t at, uint64_t whole, uint64_t store,
                              uint64_t *status, uint64_t *bytes, uint64_t *final,
                              uint64_t *standard, uint64_t *flags)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    TAKStreamInfo local;
    GetBitContext gb;
    const uint8_t *data = whole ? j->in : j->t->pc.buffer + at;
    int size = whole ? j->size : j->t->pc.index - at;
    *bytes = 0;
    if (init_get_bits8(&gb, data, size) < 0)
        *status = 2;
    else {
        *status = ff_tak_decode_frame_header(j->avctx, &gb, store ? &j->t->info : &local, 127) < 0;
        *bytes = get_bits_count(&gb) / 8;
    }
    *final = j->t->info.last_frame_samples;
    *standard = j->t->info.frame_samples;
    *flags = j->t->info.flags;
    return true;
}

bool ff_vive_tak_probe_crc(uint64_t ctx, uint64_t at, uint64_t size, uint64_t *valid)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    *valid = !ff_tak_check_crc(j->t->pc.buffer + at, size);
    return true;
}

bool ff_vive_tak_parser_metadata(uint64_t ctx, uint64_t duration, uint64_t key, uint64_t set_key)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    j->s->duration = duration;
    if (set_key)
        j->s->key_frame = key;
    return true;
}

bool ff_vive_tak_deliver(uint64_t ctx, uint64_t boundary, uint64_t offset, uint64_t remaining,
                         uint64_t *status, uint64_t *size)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    j->out = offset ? j->in + offset : j->in;
    j->out_size = remaining;
    *status = (int64_t)ff_combine_frame(&j->t->pc, (int)boundary, &j->out, &j->out_size);
    *size = j->out_size;
    return true;
}

bool ff_vive_tak_parser_overread(uint64_t ctx, uint64_t count)
{
    TAKParseCall *j = (void *)(uintptr_t)ctx;
    j->t->pc.overread = count;
    return true;
}

static int tak_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                     const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    TAKParseContext *t = s->priv_data;
    TAKParseCall call = { s, avctx, t, buf, NULL, size, 0 };
    uint64_t used = 0, output = 0;
    bool ok = vive_tak_parser((uintptr_t)&call, size, !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES),
                              TAK_MAX_FRAME_HEADER_BYTES, t->pc.index, t->cursor, t->started,
                              &used, &output, &t->cursor, &t->started);
    *out = output == 1 ? buf : output == 2 ? call.out : NULL;
    *out_size = output == 1 ? size : output == 2 ? call.out_size : 0;
    return ok ? (int)used : AVERROR_INVALIDDATA;
}
