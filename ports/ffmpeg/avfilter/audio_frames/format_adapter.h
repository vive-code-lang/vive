/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

/* AVOption arrays retain their native element type and allocator. */
#define VAF_TERMINATE(name, field, sentinel)                            \
bool name(uint64_t raw, uint64_t count)                                 \
{                                                                       \
    AFormatContext *s = ((AVFilterContext *)(uintptr_t)raw)->priv;      \
    void *list = av_realloc_array(s->field, count + 1, sizeof(*s->field)); \
    if (!list)                                                          \
        return false;                                                   \
    s->field = list;                                                    \
    s->field[count] = sentinel;                                         \
    return true;                                                        \
}
VAF_TERMINATE(vaf_end_formats, formats, AV_SAMPLE_FMT_NONE)
VAF_TERMINATE(vaf_end_rates, sample_rates, -1)
VAF_TERMINATE(vaf_end_layouts, channel_layouts, (AVChannelLayout){0})
#undef VAF_TERMINATE

#define VAF_SELECT(name, field, set_list)                               \
bool name(uint64_t raw, uint64_t input, uint64_t output, uint64_t *ret) \
{                                                                       \
    const AVFilterContext *ctx = (const AVFilterContext *)(uintptr_t)raw; \
    const AFormatContext *s = ctx->priv;                                \
    *ret = set_list(ctx, (AVFilterFormatsConfig **)(uintptr_t)input,    \
                    (AVFilterFormatsConfig **)(uintptr_t)output, s->field); \
    return true;                                                        \
}
VAF_SELECT(vaf_select_formats, formats, ff_set_sample_formats_from_list2)
VAF_SELECT(vaf_select_rates, sample_rates, ff_set_common_samplerates_from_list2)
VAF_SELECT(vaf_select_layouts, channel_layouts, ff_set_common_channel_layouts_from_list2)
#undef VAF_SELECT

static av_cold int init(AVFilterContext *ctx)
{
    const AFormatContext *s = ctx->priv;
    uint64_t ret;
    return vive_af_format_init((uintptr_t)ctx, s->nb_formats, s->nb_sample_rates,
                               s->nb_channel_layouts, AVERROR(ENOMEM), &ret) ? (int)ret : AVERROR_BUG;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const AFormatContext *s = ctx->priv;
    uint64_t ret;
    return ff_vive_audio_result(vive_af_format_query((uintptr_t)ctx, (uintptr_t)in, (uintptr_t)out, s->nb_formats,
                                s->nb_sample_rates, s->nb_channel_layouts, &ret), &ret);
}
