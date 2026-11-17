/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "graph_formats.h"

typedef struct VGFView {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    size_t field;
    int explicit_config;
} VGFView;

bool vgf_link_config(uint64_t view, uint64_t side, uint64_t index,
                     uint64_t *config, uint64_t *link)
{
    VGFView *v = (VGFView *)(uintptr_t)view;
    AVFilterLink *l = (side ? v->ctx->outputs : v->ctx->inputs)[index];
    AVFilterFormatsConfig *cfg = NULL;
    if (v->explicit_config)
        cfg = (side ? v->out : v->in)[index];
    else if (l)
        cfg = side ? &l->incfg : &l->outcfg;
    *config = (uintptr_t)cfg;
    *link = (uintptr_t)l;
    return true;
}

static int vgf_is_layout(const VGFView *v)
{
    return v->field == offsetof(AVFilterFormatsConfig, channel_layouts);
}

static AVFilterFormats **vgf_format_slot(const VGFView *v, AVFilterFormatsConfig *cfg)
{
    return (AVFilterFormats **)((uint8_t *)cfg + v->field);
}

bool vgf_vacant(uint64_t view, uint64_t config, uint64_t *empty)
{
    VGFView *v = (VGFView *)(uintptr_t)view;
    AVFilterFormatsConfig *cfg = (AVFilterFormatsConfig *)(uintptr_t)config;
    *empty = vgf_is_layout(v) ? !cfg->channel_layouts : !*vgf_format_slot(v, cfg);
    return true;
}

bool vgf_link_type(uint64_t link, uint64_t *media)
{
    *media = ((AVFilterLink *)(uintptr_t)link)->type;
    return true;
}

bool vgf_attach(uint64_t view, uint64_t config, uint64_t list, uint64_t *status)
{
    VGFView *v = (VGFView *)(uintptr_t)view;
    AVFilterFormatsConfig *cfg = (AVFilterFormatsConfig *)(uintptr_t)config;
    *status = vgf_is_layout(v)
        ? ff_channel_layouts_ref((AVFilterChannelLayouts *)(uintptr_t)list, &cfg->channel_layouts)
        : ff_formats_ref((AVFilterFormats *)(uintptr_t)list, vgf_format_slot(v, cfg));
    return true;
}

bool vgf_references(uint64_t view, uint64_t list, uint64_t *count)
{
    VGFView *v = (VGFView *)(uintptr_t)view;
    *count = vgf_is_layout(v) ? ((AVFilterChannelLayouts *)(uintptr_t)list)->refcount
                              : ((AVFilterFormats *)(uintptr_t)list)->refcount;
    return true;
}

bool vgf_release(uint64_t view, uint64_t list)
{
    VGFView *v = (VGFView *)(uintptr_t)view;
    if (vgf_is_layout(v)) {
        AVFilterChannelLayouts *layouts = (AVFilterChannelLayouts *)(uintptr_t)list;
        ff_channel_layouts_unref(&layouts);
    } else {
        AVFilterFormats *formats = (AVFilterFormats *)(uintptr_t)list;
        ff_formats_unref(&formats);
    }
    return true;
}

static int vgf_connect(const AVFilterContext *ctx, int explicit_config,
                       AVFilterFormatsConfig **in, AVFilterFormatsConfig **out,
                       size_t field, void *list, enum AVMediaType media)
{
    VGFView view = { ctx, in, out, field, explicit_config };
    uint64_t status;
    return vive_graph_formats_connect((uintptr_t)&view, (uintptr_t)list, media,
                                      ctx->nb_inputs, ctx->nb_outputs, AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}

static const FFFilter *vgf_filter(uint64_t raw)
{
    return fffilter(((AVFilterContext *)(uintptr_t)raw)->filter);
}

#define VGF_MAKE(name, constructor, member)                            \
    bool vgf_##name(uint64_t raw, uint64_t *list)                      \
    {                                                                 \
        *list = (uintptr_t)constructor(vgf_filter(raw)->formats.member); \
        return true;                                                  \
    }
VGF_MAKE(pixel_list, ff_make_pixel_format_list, pixels_list)
VGF_MAKE(sample_list, ff_make_sample_format_list, samples_list)
VGF_MAKE(single_pixel, ff_make_formats_list_singleton, pix_fmt)
VGF_MAKE(single_sample, ff_make_formats_list_singleton, sample_fmt)
#undef VGF_MAKE

bool vgf_first_type(uint64_t raw, uint64_t side, uint64_t *media)
{
    const AVFilterContext *ctx = (const AVFilterContext *)(uintptr_t)raw;
    *media = (side ? ctx->outputs : ctx->inputs)[0]->type;
    return true;
}

bool vgf_all_formats(uint64_t media, uint64_t *list)
{
    *list = (uintptr_t)ff_all_formats((enum AVMediaType)media);
    return true;
}

bool vgf_common(uint64_t raw, uint64_t list, uint64_t *status)
{
    *status = ff_set_common_formats((AVFilterContext *)(uintptr_t)raw,
                                    (AVFilterFormats *)(uintptr_t)list);
    return true;
}

#define VGF_ALL(name, setter)                                \
    bool vgf_##name(uint64_t raw, uint64_t *status)          \
    {                                                        \
        *status = setter((AVFilterContext *)(uintptr_t)raw); \
        return true;                                         \
    }
VGF_ALL(spaces, ff_set_common_all_color_spaces)
VGF_ALL(ranges, ff_set_common_all_color_ranges)
VGF_ALL(alpha, ff_set_common_all_alpha_modes)
VGF_ALL(channels, ff_set_common_all_channel_counts)
VGF_ALL(rates, ff_set_common_all_samplerates)
#undef VGF_ALL
