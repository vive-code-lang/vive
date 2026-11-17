/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static const char *text(const char *s) { return s ? s : "<null>"; }

static void catalog(const AVClass *cls)
{
    const AVOption *o = NULL;
    printf("class %s %d %d %d %d %d %d %d\n", cls->class_name, cls->version, cls->category,
           cls->log_level_offset_offset, !!cls->item_name, !!cls->child_next,
           !!cls->child_class_iterate, !!cls->get_category);
    while ((o = av_opt_next(&cls, o))) {
        uint64_t val, lo, hi;
        memcpy(&val, &o->default_val, sizeof(val));
        memcpy(&lo, &o->min, sizeof(lo));
        memcpy(&hi, &o->max, sizeof(hi));
        printf("opt %s|%s|%s|%d|%d|%d|%"PRIx64"|%"PRIx64"|%"PRIx64"\n",
               o->name, text(o->help), text(o->unit), o->offset, o->type, o->flags, val, lo, hi);
    }
}

typedef struct Private { const AVClass *class; int number; char *label; } Private;
static const AVOption private_options[] = {
    { .name="number", .type=AV_OPT_TYPE_INT, .offset=offsetof(Private, number), .default_val.i64=7, .min=-7, .max=77 },
    { .name="label", .type=AV_OPT_TYPE_STRING, .offset=offsetof(Private, label), .default_val.str="test label" },
    { 0 }
};
static const AVClass private_class = {
    .class_name="test private", .option=private_options, .version=LIBAVUTIL_VERSION_INT,
};
static const FFCodecDefault overrides[] = { {"threads", "2"}, {"dump_separator", " :: "}, {0} };

static void context(const AVCodec *codec, int synthetic)
{
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    const AVClass *cls = avcodec_get_class();
    void *child;
    const AVOption *o = NULL;
    av_assert0(ctx && ctx->av_class == cls);
    child = av_opt_child_next(ctx, NULL);
    printf("context %s %d %d %"PRId64" %d %d %d %d %d %d %d %d %d %d %d %d\n",
           cls->item_name(ctx), ctx->codec_type, ctx->codec_id, ctx->bit_rate, ctx->pix_fmt, ctx->sample_fmt,
           ctx->sw_pix_fmt, ctx->ch_layout.order, ctx->thread_count, cls->get_category(ctx),
           !!ctx->priv_data, !!child, child && child == ctx->priv_data, !av_opt_child_next(ctx, ctx),
           ctx->codec == codec, ctx->codec_type == (codec ? codec->type : AVMEDIA_TYPE_UNKNOWN));
    printf("callbacks %d %d %d %d %d rational %d/%d %d/%d %d/%d %d/%d\n",
           ctx->get_buffer2 == avcodec_default_get_buffer2, ctx->get_format == avcodec_default_get_format,
           ctx->get_encode_buffer == avcodec_default_get_encode_buffer, ctx->execute == avcodec_default_execute,
           ctx->execute2 == avcodec_default_execute2, ctx->time_base.num, ctx->time_base.den,
           ctx->framerate.num, ctx->framerate.den, ctx->pkt_timebase.num, ctx->pkt_timebase.den,
           ctx->sample_aspect_ratio.num, ctx->sample_aspect_ratio.den);
    if (synthetic && child) {
        Private *p = child;
        printf("private %s %d %s\n", p->class->class_name, p->number, text(p->label));
    }
    while ((o = av_opt_next(ctx, o))) {
        uint8_t *value = NULL;
        int rc;
        if (o->type == AV_OPT_TYPE_CONST)
            continue;
        rc = av_opt_get(ctx, o->name, AV_OPT_ALLOW_NULL, &value);
        printf("field %s %d %s\n", o->name, rc, text((char *)value));
        av_free(value);
    }
    av_assert0(av_opt_set(ctx, "dump_separator", "changed", 0) >= 0);
    ctx->extradata = av_malloc(17); ctx->subtitle_header = av_malloc(3);
    ctx->intra_matrix = av_calloc(64, sizeof(*ctx->intra_matrix));
    ctx->inter_matrix = av_calloc(64, sizeof(*ctx->inter_matrix));
    ctx->chroma_intra_matrix = av_calloc(64, sizeof(*ctx->chroma_intra_matrix));
    ctx->rc_override = av_calloc(2, sizeof(*ctx->rc_override));
    avcodec_free_context(&ctx);
    av_assert0(!ctx);
    avcodec_free_context(&ctx);
}

/* A user's AVBuffer destructor can re-enter libavcodec or replace the owner. */
struct Owner { AVCodecContext *context; int replace, calls; };
static void finalize(void *opaque, uint8_t *data)
{
    struct Owner *o = opaque;
    o->calls++;
    av_free(data);
    if (o->replace)
        o->context = avcodec_alloc_context3(NULL);
    else
        avcodec_free_context(&o->context);
}

static int reenter(int replace)
{
    struct Owner o = { .context=avcodec_alloc_context3(NULL), .replace=replace };
    av_assert0(o.context);
    o.context->hw_frames_ctx = av_buffer_create(av_malloc(1), 1, finalize, &o, 0);
    av_assert0(o.context->hw_frames_ctx);
    avcodec_free_context(&o.context);
    printf("owner after callback %d %d\n", o.calls, !!o.context);
    if (o.calls != 1 || !!o.context != replace)
        return 2;
    avcodec_free_context(&o.context);
    return 0;
}

static int refused(void)
{
    char large[16384];
    FFCodecDefault values[] = { {"dump_separator", large}, {0} };
    FFCodec mock = { .p.name="refused", .p.type=AVMEDIA_TYPE_VIDEO, .p.priv_class=&private_class,
                     .priv_data_size=sizeof(Private), .defaults=values };
    AVCodecContext *ctx;
    memset(large, 'x', sizeof(large)-1); large[sizeof(large)-1] = 0;
    av_max_alloc(sizeof(AVCodecContext) + 256);
    ctx = avcodec_alloc_context3(&mock.p);
    av_max_alloc(SIZE_MAX);
    printf("refused override %d\n", !ctx);
    if (ctx) { avcodec_free_context(&ctx); return 2; }
    return 0;
}

int main(int argc, char **argv)
{
    void *iter = NULL;
    const AVClass *cls, *context_class = avcodec_get_class();
    const AVCodec *codec;
    int count = 0;
    av_log_set_level(AV_LOG_ERROR);
    if (argc > 1 && !strcmp(argv[1], "reenter")) return reenter(0);
    if (argc > 1 && !strcmp(argv[1], "replace")) return reenter(1);
    if (argc > 1 && !strcmp(argv[1], "refused")) return refused();
    catalog(context_class);
    catalog(avcodec_get_subtitle_rect_class());
    printf("item when absent %s\n", context_class->item_name(NULL));
    while ((cls = av_opt_child_class_iterate(context_class, &iter)))
        printf("child class %s\n", cls->class_name);
    context(NULL, 0);
    iter = NULL;
    while ((codec = av_codec_iterate(&iter))) {
        context(codec, 0);
        count++;
    }
    for (int m = AVMEDIA_TYPE_UNKNOWN; m < AVMEDIA_TYPE_NB; m++)
        for (int variant = 0; variant < 8; variant++) {
            FFCodec mock = { .p.name="test", .p.type=m, .p.id=AV_CODEC_ID_NONE, .is_decoder=variant & 1,
                             .priv_data_size=variant & 2 ? sizeof(Private) : 0,
                             .p.priv_class=variant & 4 ? &private_class : NULL, .defaults=overrides };
            context(&mock.p, 1);
        }
    printf("registered %d\n", count);
    return 0;
}
