/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>

typedef struct MP4VParserJob {
    AVCodecParserContext *parser;
    AVCodecContext *avctx;
    struct Mp4vParseContext *priv;
    const uint8_t *data, **out;
    int size, *out_size;
} MP4VParserJob;

#define PARSER_JOB MP4VParserJob *j = (MP4VParserJob *)(uintptr_t)job
static inline bool ff_vive_mp4v_parser_state(uint64_t job, uint64_t *found,
                                             uint64_t *state, uint64_t *complete)
{
    PARSER_JOB;
    *found = j->priv->pc.frame_start_found;
    *state = j->priv->pc.state;
    *complete = !!(j->parser->flags & PARSER_FLAG_COMPLETE_FRAMES);
    return true;
}
static inline bool ff_vive_mp4v_parser_save(uint64_t job, uint64_t found, uint64_t state)
{
    PARSER_JOB;
    j->priv->pc.frame_start_found = found;
    j->priv->pc.state = state;
    return true;
}
static inline bool ff_vive_mp4v_parser_combine(uint64_t job, uint64_t boundary,
                                               uint64_t *refused, uint64_t *size)
{
    PARSER_JOB;
    *refused = ff_combine_frame(&j->priv->pc, (int)boundary, &j->data, &j->size) < 0;
    *size = j->size;
    return true;
}
static inline bool ff_vive_mp4v_parser_empty(uint64_t job)
{
    PARSER_JOB;
    *j->out = NULL;
    *j->out_size = 0;
    return true;
}
static inline bool ff_vive_mp4v_header_state(uint64_t job, uint64_t *first, uint64_t *extra)
{
    PARSER_JOB;
    j->priv->dec_ctx.h.c.avctx = j->avctx;
    *first = j->priv->first_picture;
    *extra = j->avctx->extradata_size;
    return true;
}
static inline bool ff_vive_mp4v_header(uint64_t job, uint64_t extra, uint64_t *code)
{
    PARSER_JOB;
    GetBitContext gb;
    init_get_bits(&gb, extra ? j->avctx->extradata : j->data,
                  8 * (extra ? j->avctx->extradata_size : j->size));
    *code = (uint32_t)ff_mpeg4_parse_picture_header(&j->priv->dec_ctx, &gb, extra, 1);
    return true;
}
static inline bool ff_vive_mp4v_header_log(uint64_t job)
{
    PARSER_JOB;
    av_log(j->avctx, AV_LOG_WARNING, "Failed to parse extradata\n");
    return true;
}
static inline bool ff_vive_mp4v_parser_dimensions(uint64_t job, uint64_t *width, uint64_t *missing)
{
    PARSER_JOB;
    MPVContext *s = &j->priv->dec_ctx.h.c;
    j->avctx->has_b_frames = !s->low_delay;
    *width = s->width;
    *missing = !j->avctx->width || !j->avctx->height || !j->avctx->coded_width || !j->avctx->coded_height;
    return true;
}
static inline bool ff_vive_mp4v_parser_resize(uint64_t job, uint64_t *result)
{
    PARSER_JOB;
    MPVContext *s = &j->priv->dec_ctx.h.c;
    *result = (uint32_t)ff_set_dimensions(j->avctx, s->width, s->height);
    return true;
}
static inline bool ff_vive_mp4v_parser_timing(uint64_t job, uint64_t *enabled, uint64_t *rate)
{
    PARSER_JOB;
    *enabled = !!(j->parser->flags & PARSER_FLAG_USE_CODEC_TS);
    *rate = (uint32_t)j->avctx->framerate.num;
    return true;
}
static inline bool ff_vive_mp4v_parser_clock(uint64_t job)
{
    PARSER_JOB;
    j->parser->pts = av_rescale_q(j->priv->dec_ctx.h.c.time, (AVRational){1, j->avctx->framerate.num},
                                  (AVRational){1, 1200000});
    return true;
}
static inline bool ff_vive_mp4v_parser_picture(uint64_t job)
{
    PARSER_JOB;
    j->parser->pict_type = j->priv->dec_ctx.h.c.pict_type;
    j->priv->first_picture = 0;
    return true;
}
static inline bool ff_vive_mp4v_parser_publish(uint64_t job)
{
    PARSER_JOB;
    *j->out = j->data;
    *j->out_size = j->size;
    return true;
}
#undef PARSER_JOB

#include <vive_mp4v_parser_local.h>
static av_cold int mpeg4video_parse_init(AVCodecParserContext *ctx)
{
    struct Mp4vParseContext *p = ctx->priv_data;
    p->first_picture = 1;
    p->dec_ctx.quant_precision = 5;
    p->dec_ctx.h.c.slice_context_count = 1;
    p->dec_ctx.showed_packed_warning = 1;
    return 0;
}
static int mpeg4video_parse(AVCodecParserContext *ctx, AVCodecContext *avctx, const uint8_t **out,
                            int *out_size, const uint8_t *buf, int size)
{
    MP4VParserJob job = { ctx, avctx, ctx->priv_data, buf, out, size, out_size };
    uint64_t consumed;
    return vive_mp4v_parser((uintptr_t)&job, buf, size, &consumed) ? (int)consumed : AVERROR_INVALIDDATA;
}
