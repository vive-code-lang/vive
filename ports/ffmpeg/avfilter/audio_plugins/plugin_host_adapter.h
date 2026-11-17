/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PLUGIN_HOST_ADAPTER_H
#define VIVE_PLUGIN_HOST_ADAPTER_H
#include "plugin_host_api.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/formats.h"

typedef struct VivePluginFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    int rate;
    AVFilterChannelLayouts *layout;
} VivePluginFormats;

static inline int vplug_float(VivePluginFormats *q)
{
    const enum AVSampleFormat fmts[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE };
    return ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, fmts);
}
static inline int vplug_rate(VivePluginFormats *q)
{
    const int rates[] = {q->rate, -1};
    return ff_set_common_samplerates_from_list2(q->ctx, q->in, q->out, rates);
}
static inline int vplug_layout(VivePluginFormats *q, uint64_t count, bool stereo)
{
    AVChannelLayout chl = stereo ? (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO : FF_COUNT2LAYOUT(count);
    q->layout = NULL;
    return ff_add_channel_layout(&q->layout, &chl);
}
#define VIVE_PLUGIN_FORMAT_HOST(tag) \
bool vplug_##tag##_float(uint64_t h, uint64_t *r) \
{ *r = vplug_float((VivePluginFormats *)(uintptr_t)h); return true; } \
bool vplug_##tag##_rate(uint64_t h, uint64_t *r) \
{ *r = vplug_rate((VivePluginFormats *)(uintptr_t)h); return true; } \
bool vplug_##tag##_all_counts(uint64_t h, uint64_t *r) \
{ VivePluginFormats *q = (VivePluginFormats *)(uintptr_t)h; *r = ff_set_common_all_channel_counts2(q->ctx,q->in,q->out); return true; } \
bool vplug_##tag##_layout(uint64_t h, uint64_t n, uint64_t stereo, uint64_t *r) \
{ *r = vplug_layout((VivePluginFormats *)(uintptr_t)h, n, stereo); return true; } \
bool vplug_##tag##_common(uint64_t h, uint64_t *r) \
{ VivePluginFormats *q = (VivePluginFormats *)(uintptr_t)h; *r = ff_set_common_channel_layouts2(q->ctx,q->in,q->out,q->layout); return true; } \
bool vplug_##tag##_ref(uint64_t h, uint64_t output, uint64_t *r) \
{ VivePluginFormats *q = (VivePluginFormats *)(uintptr_t)h; *r = ff_channel_layouts_ref(q->layout, &(output?q->out:q->in)[0]->channel_layouts); return true; }
#endif
