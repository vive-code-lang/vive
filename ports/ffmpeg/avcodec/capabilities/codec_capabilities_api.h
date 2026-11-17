/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_capabilities.h>
#include <codec_capability_rows.h>
#define CCFG_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CCFG_PTR(T, p) ((T *)(uintptr_t)(p))
#define CCFG_CALL(name, ...) av_assert0(vive_ccfg_##name(__VA_ARGS__))

typedef struct CcfgQuery {
    const AVCodecContext *ctx;
    const AVCodec *codec;
    enum AVCodecConfig kind;
    unsigned flags;
    const void **list;
    int *count;
} CcfgQuery;

bool ff_vive_ccfg_selected(uint64_t job, uint64_t *codec)
{ *codec = CCFG_WORD(CCFG_PTR(CcfgQuery, job)->codec); return true; }
bool ff_vive_ccfg_bound(uint64_t job, uint64_t *codec)
{
    const AVCodecContext *c = CCFG_PTR(CcfgQuery, job)->ctx;
    *codec = CCFG_WORD(c ? c->codec : NULL);
    return true;
}
bool ff_vive_ccfg_custom(uint64_t codec, uint64_t *present)
{ *present = !!ffcodec(CCFG_PTR(const AVCodec, codec))->get_supported_config; return true; }
bool ff_vive_ccfg_query(uint64_t job, uint64_t codec, uint64_t *rc)
{
    const AVCodec *c = CCFG_PTR(const AVCodec, codec);
    CcfgQuery *q = CCFG_PTR(CcfgQuery, job);
    *rc = (uint64_t)(int64_t)ffcodec(c)->get_supported_config(q->ctx, c, q->kind, q->flags, q->list, q->count);
    return true;
}
bool ff_vive_ccfg_media(uint64_t codec, uint64_t *media)
{ *media = (uint64_t)(int64_t)CCFG_PTR(const AVCodec, codec)->type; return true; }

FF_DISABLE_DEPRECATION_WARNINGS
bool ff_vive_ccfg_table(uint64_t codec, uint64_t kind, uint64_t *table)
{
    const AVCodec *c = CCFG_PTR(const AVCodec, codec);
    switch ((enum AVCodecConfig)kind) {
    case AV_CODEC_CONFIG_PIX_FORMAT:    *table = CCFG_WORD(c->pix_fmts); break;
    case AV_CODEC_CONFIG_FRAME_RATE:    *table = CCFG_WORD(c->supported_framerates); break;
    case AV_CODEC_CONFIG_SAMPLE_RATE:   *table = CCFG_WORD(c->supported_samplerates); break;
    case AV_CODEC_CONFIG_SAMPLE_FORMAT: *table = CCFG_WORD(c->sample_fmts); break;
    default:                            *table = CCFG_WORD(c->ch_layouts); break;
    }
    return true;
}
FF_ENABLE_DEPRECATION_WARNINGS
bool ff_vive_ccfg_field(uint64_t list, uint64_t kind, uint64_t i, uint64_t *value)
{
    switch ((enum AVCodecConfig)kind) {
    case AV_CODEC_CONFIG_PIX_FORMAT:    *value = (uint32_t)CCFG_PTR(const enum AVPixelFormat, list)[i]; break;
    case AV_CODEC_CONFIG_FRAME_RATE:    *value = (uint32_t)CCFG_PTR(const AVRational, list)[i].num; break;
    case AV_CODEC_CONFIG_SAMPLE_RATE:   *value = (uint32_t)CCFG_PTR(const int, list)[i]; break;
    case AV_CODEC_CONFIG_SAMPLE_FORMAT: *value = (uint32_t)CCFG_PTR(const enum AVSampleFormat, list)[i]; break;
    default:                            *value = (uint32_t)CCFG_PTR(const AVChannelLayout, list)[i].nb_channels; break;
    }
    return true;
}
bool ff_vive_ccfg_mask(uint64_t codec, uint64_t kind, uint64_t *mask)
{
    const FFCodec *c = ffcodec(CCFG_PTR(const AVCodec, codec));
    *mask = kind == AV_CODEC_CONFIG_COLOR_RANGE ? c->color_ranges : c->alpha_modes;
    return true;
}
bool ff_vive_ccfg_slice(uint64_t kind, uint64_t i, uint64_t *out)
{
    *out = kind == AV_CODEC_CONFIG_COLOR_RANGE ? CCFG_WORD(ccfg_ranges + i) : CCFG_WORD(ccfg_alpha + i);
    return true;
}
bool ff_vive_ccfg_list(uint64_t job, uint64_t addr)
{ *CCFG_PTR(CcfgQuery, job)->list = CCFG_PTR(const void, addr); return true; }
bool ff_vive_ccfg_count(uint64_t job, uint64_t size)
{ *CCFG_PTR(CcfgQuery, job)->count = (int)size; return true; }
bool ff_vive_ccfg_invalid(uint64_t *rc) { *rc = (uint64_t)(int64_t)AVERROR(EINVAL); return true; }

int ff_default_get_supported_config(const AVCodecContext *ctx, const AVCodec *codec, enum AVCodecConfig config,
                                    unsigned flags, const void **out, int *count)
{
    uint64_t result;
    CcfgQuery q = { ctx, codec, config, flags, out, count };
    CCFG_CALL(defaults, CCFG_WORD(&q), CCFG_WORD(codec), (uint32_t)config, &result);
    return (int)result;
}
int avcodec_get_supported_config(const AVCodecContext *ctx, const AVCodec *codec, enum AVCodecConfig config,
                                 unsigned flags, const void **out, int *count)
{
    uint64_t result;
    int dummy;
    CcfgQuery q = { ctx, codec, config, flags, out, count ? count : &dummy };
    CCFG_CALL(query, CCFG_WORD(&q), (uint32_t)config, &result);
    return (int)result;
}
