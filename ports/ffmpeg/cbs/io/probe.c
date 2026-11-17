/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#ifdef TEST_FORMAT
#include "libavformat/cbs.h"
#endif
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs_internal.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

typedef struct Scenario {
    int branch, split_error, assemble_error, write_error, refuse_after_assemble;
    int out_size, need, frees;
} Scenario;

static void log_message(void *obj, int level, const char *format, va_list ap)
{
    printf("log %d ", level);
    vprintf(format, ap);
}

static void release(AVRefStructOpaque opaque, void *value)
{
    Scenario *s = opaque.nc;
    ++s->frees;
}

static void contexts(void)
{
    CodedBitstreamContext *saved = (void *)(uintptr_t)1;
    printf("unsupported %d ", CBS_FUNC(init)(&saved, AV_CODEC_ID_NONE, NULL));
    printf("%d\n", saved == (void *)(uintptr_t)1);
    for (int i = 0; CBS_FUNC(all_codec_ids)[i] != AV_CODEC_ID_NONE; ++i) {
        for (int attempt = 0; attempt < 3; ++attempt) {
            CodedBitstreamContext *ctx = NULL;
            av_max_alloc(attempt == 0 ? 0 : attempt == 1 ? sizeof(*ctx) : INT_MAX);
            int ret = CBS_FUNC(init)(&ctx, CBS_FUNC(all_codec_ids)[i], NULL);
            av_max_alloc(INT_MAX);
            printf("open %d %d %d", CBS_FUNC(all_codec_ids)[i], attempt, ret);
            if (ctx) {
                printf(" private %d %d %d %d", !!ctx->priv_data, ctx->trace_context == ctx,
                       ctx->trace_level, !!ctx->decompose_unit_types);
                CBS_FUNC(flush)(ctx);
            }
            CBS_FUNC(close)(&ctx);
            CBS_FUNC(close)(&ctx);
            printf(" closed %d\n", ctx == NULL);
        }
    }
}

static int split(CodedBitstreamContext *ctx, CodedBitstreamFragment *f, int header)
{
    Scenario *s = ctx->priv_data;
    printf("split %d %zu", header, f->data_size);
    for (size_t i = 0; i < f->data_size; ++i)
        printf(" %02x", f->data[i]);
    printf(" padding %u %u\n", f->data[f->data_size], f->data[f->data_size + AV_INPUT_BUFFER_PADDING_SIZE - 1]);
    for (int i = 0; i < f->data_size; ++i) {
        int err = CBS_FUNC(append_unit_data)(f, f->data[i], &f->data[i], 1, f->data_ref);
        if (err < 0)
            return err;
        CodedBitstreamUnit *u = &f->units[i];
        u->content = u->content_ref = av_refstruct_alloc_ext(1, 0, s, release);
        *(uint8_t *)u->content = 0xee;
        if (s->split_error && i == 1)
            return AVERROR_INVALIDDATA;
    }
    return 0;
}

static const CodedBitstreamUnitType chosen[] = { 4, 2, 2 };

static int read_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *u)
{
    Scenario *s = ctx->priv_data;
    printf("read %u %d\n", u->type, s->frees);
    u->content = u->content_ref = av_refstruct_alloc_ext(1, 0, s, release);
    *(uint8_t *)u->content = 0x80 + u->type;
    if (s->branch == 1 && u->type == 1) {
        ctx->decompose_unit_types = chosen;
        ctx->nb_decompose_unit_types = 3;
    }
    if (u->type == 2)
        return AVERROR(ENOSYS);
    if (u->type == 3)
        return AVERROR(EAGAIN);
    if (u->type == 4 && s->branch == 2)
        return AVERROR_INVALIDDATA;
    return 0;
}

#if CBS_WRITE
static int write_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *u, PutBitContext *pb)
{
    Scenario *s = ctx->priv_data;
    printf("write %u %zu\n", u->type, ctx->write_buffer_size);
    if (s->need > ctx->write_buffer_size)
        return AVERROR(ENOSPC);
    if (s->write_error && u->type == 3)
        return AVERROR_INVALIDDATA;
    int n = (u->type * 5 + s->branch) % 20;
    if (n)
        put_bits(pb, n, 0x91ac & ((1u << n) - 1));
    return 0;
}

static int assemble(CodedBitstreamContext *ctx, CodedBitstreamFragment *f)
{
    Scenario *s = ctx->priv_data;
    printf("assemble %d\n", s->assemble_error);
    if (s->assemble_error)
        return AVERROR_INVALIDDATA;
    f->data_ref = av_buffer_alloc((size_t)s->out_size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!f->data_ref)
        return AVERROR(ENOMEM);
    f->data = f->data_ref->data;
    f->data_size = s->out_size;
    for (int k = 0; k < s->out_size; ++k)
        f->data[k] = 0x38 + k;
    if (s->refuse_after_assemble)
        av_max_alloc(1);
    return 0;
}
#endif

static const CodedBitstreamType codec = {
    .split_fragment = split, .read_unit = read_unit,
#if CBS_WRITE
    .write_unit = write_unit, .assemble_fragment = assemble,
#endif
};

static void observe(CodedBitstreamFragment *f)
{
    printf("frag %d %zu %zu %d", !!f->data, f->data_size, f->data_bit_padding,
           f->data_ref ? av_buffer_get_ref_count(f->data_ref) : 0);
    for (int i = 0; i < f->nb_units; ++i) {
        CodedBitstreamUnit *u = &f->units[i];
        printf(" [t%u d%d/%zu/%zu", u->type, !!u->data, u->data_size, u->data_bit_padding);
        if (u->data)
            for (size_t n = 0; n < u->data_size; ++n)
                printf(".%02x", u->data[n]);
        printf(" c%d/%d]", u->content ? *(uint8_t *)u->content : -1, !!u->content_ref);
    }
    putchar('\n');
}

static void reads(void)
{
    const uint8_t values[] = { 1, 2, 3, 4, 5 };
    for (int api = 0; api < 8; ++api) {
        for (int test = 0; test < 7; ++test) {
            Scenario s = { .branch = test, .split_error = test == 5 };
            CodedBitstreamContext ctx = { .codec = &codec, .priv_data = &s };
            CodedBitstreamFragment f = { 0 };
            AVPacket packet = { 0 };
            AVCodecContext avctx = { 0 };
            AVCodecParameters parameters = { 0 };
            AVBufferRef *buf = av_buffer_alloc(sizeof(values) + 1 + AV_INPUT_BUFFER_PADDING_SIZE);
            memset(buf->data, 0xb7, buf->size);
            uint8_t *p = buf->data + 1;
            memcpy(p, values, sizeof(values));
            if (test == 3 || test == 4) {
                ctx.decompose_unit_types = chosen;
                ctx.nb_decompose_unit_types = test == 3 ? 3 : 0;
            }
            packet.data = parameters.extradata = avctx.extradata = p;
            packet.size = parameters.extradata_size = avctx.extradata_size = sizeof(values);
            if (api == 2)
                packet.buf = av_buffer_ref(buf);
            if (api == 6)
                memcpy(av_packet_new_side_data(&packet, AV_PKT_DATA_NEW_EXTRADATA, sizeof(values)), p, sizeof(values));
            if (test == 6)
                av_max_alloc(1);
            int err;
            switch (api) {
            case 0: err = CBS_FUNC(read)(&ctx, &f, NULL, p, sizeof(values)); break;
            case 1: err = CBS_FUNC(read)(&ctx, &f, buf, p, sizeof(values)); break;
            case 2: case 3: err = CBS_FUNC(read_packet)(&ctx, &f, &packet); break;
            case 4: err = CBS_FUNC(read_extradata)(&ctx, &f, &parameters); break;
            case 5: err = CBS_FUNC(read_extradata_from_codec)(&ctx, &f, &avctx); break;
            default: err = CBS_FUNC(read_packet_side_data)(&ctx, &f, &packet); break;
            }
            av_max_alloc(INT_MAX);
            printf("input %d %d %d %d %d: ", api, test, err, f.data == p, s.frees);
            observe(&f);
            CBS_FUNC(fragment_free)(&f);
            printf("released %d\n", s.frees);
            av_packet_unref(&packet);
            av_buffer_unref(&buf);
        }
    }
}

#if CBS_WRITE
static void writes(void)
{
    for (int api = 0; api < 3; ++api) {
        for (int test = 0; test < 11; ++test) {
            uint8_t values[] = {0xa1, 0xb2, 0xc3};
            Scenario s = { .branch = test, .write_error = test == 2, .assemble_error = test == 3,
                           .out_size = test == 4 ? 0 : 3, .refuse_after_assemble = test == 5,
                           .need = test == 1 ? 64 : 0 };
            CodedBitstreamContext ctx = { .codec = &codec, .priv_data = &s };
            CodedBitstreamFragment f = { 0 };
            AVCodecParameters par = { 0 };
            AVPacket pkt = { 0 };
            if (test != 6 && test != 7) {
                ctx.write_buffer_size = test == 1 ? 2 : 32;
                ctx.write_buffer = av_malloc(ctx.write_buffer_size);
            }
            av_new_packet(&pkt, 1);
            pkt.data[0] = 0x91;
            par.extradata = av_memdup(values, sizeof(values));
            par.extradata_size = sizeof(values);
            f.data_ref = av_buffer_alloc(20);
            f.data = f.data_ref->data;
            f.data_size = 20;
            f.data_bit_padding = 5;
            for (int i = 0; i < 3; ++i) {
                CBS_FUNC(append_unit_data)(&f, i + 2, f.data + i, 1, f.data_ref);
                f.data[i] = values[i];
                f.units[i].data_bit_padding = 5;
                if (i > 0 || test == 10)
                    f.units[i].content = &values[i];
            }
            if (test == 7 || test == 8)
                av_max_alloc(1);
            if (test == 9) {
                ctx.write_buffer_size = 8;
                s.need = 64;
                av_max_alloc(40);
            }
            int ret = api == 0 ? CBS_FUNC(write_fragment_data)(&ctx, &f) :
                      api == 1 ? CBS_FUNC(write_extradata)(&ctx, &par, &f) : CBS_FUNC(write_packet)(&ctx, &pkt, &f);
            av_max_alloc(INT_MAX);
            printf("output %d %d %d %d/%zu ", api, test, ret, !!ctx.write_buffer, ctx.write_buffer_size);
            observe(&f);
            printf("extra %d", par.extradata_size);
            for (int i = 0; i < par.extradata_size; ++i)
                printf(" %u", par.extradata[i]);
            printf(" packet %d", pkt.size);
            for (int i = 0; i < pkt.size; ++i)
                printf(" %u", pkt.data[i]);
            putchar('\n');
            av_free(ctx.write_buffer);
            av_packet_unref(&pkt);
            av_free(par.extradata);
            CBS_FUNC(fragment_free)(&f);
        }
    }
}
#endif

int main(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_message);
    contexts();
    reads();
#if CBS_WRITE
    writes();
#endif
    return 0;
}
