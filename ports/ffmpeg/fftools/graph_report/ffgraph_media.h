/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg fftools/graph/graphprint.c, Copyright (c) 2018-2025 softworkz. */
#include "vive_ffmpeg_graph_report.h"

static GraphPrintContext *ffgraph_media_out(uint64_t out)
{
    return (GraphPrintContext *)(uintptr_t)out;
}

static AVFilterLink *ffgraph_media_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

bool ffgraph_m_int(uint64_t out, const uint8_t *key, size_t key_len,
                   uint64_t value, uint64_t optional)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    avtext_print_integer(gpc->tfc, (const char *)key, (int64_t)value, optional ? gpc->opt_flags : 0);
    return true;
}

bool ffgraph_m_string(uint64_t out, const uint8_t *key, size_t key_len,
                      uint64_t value, uint64_t optional)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    avtext_print_string(gpc->tfc, (const char *)key, (const char *)(uintptr_t)value,
                        optional ? gpc->opt_flags : 0);
    return true;
}

bool ffgraph_m_text(uint64_t out, const uint8_t *key, size_t key_len,
                    const uint8_t *value, size_t value_len)
{
    avtext_print_string(ffgraph_media_out(out)->tfc, (const char *)key, (const char *)value, 0);
    return true;
}

bool ffgraph_m_quantity(uint64_t out, const uint8_t *key, size_t key_len, uint64_t value,
                        const uint8_t *unit, size_t unit_len)
{
    avtext_print_unit_integer(ffgraph_media_out(out)->tfc, (const char *)key,
                              (int64_t)value, (const char *)unit);
    return true;
}

bool ffgraph_m_type_name(uint64_t kind, uint64_t *name)
{
    *name = (uintptr_t)av_get_media_type_string((enum AVMediaType)kind);
    return true;
}

bool ffgraph_m_device(uint64_t device, uint64_t *name)
{
    const AVHWDeviceContext *hw = (const AVHWDeviceContext *)(uintptr_t)device;
    *name = (uintptr_t)av_hwdevice_get_type_name(hw->type);
    return true;
}

bool ffgraph_m_frame_device(uint64_t frames, uint64_t *device)
{
    *device = (uintptr_t)((const AVHWFramesContext *)(uintptr_t)frames)->device_ctx;
    return true;
}

bool ffgraph_m_frame_format(uint64_t frames, uint64_t software, uint64_t *name, uint64_t *alias)
{
    const AVHWFramesContext *hw = (const AVHWFramesContext *)(uintptr_t)frames;
    const AVPixFmtDescriptor *pix = av_pix_fmt_desc_get(software ? hw->sw_format : hw->format);
    *name = pix ? (uintptr_t)pix->name : 0;
    *alias = pix ? (uintptr_t)pix->alias : 0;
    return true;
}

bool ffgraph_m_frame_size(uint64_t frames, uint64_t *width, uint64_t *height, uint64_t *pool)
{
    const AVHWFramesContext *hw = (const AVHWFramesContext *)(uintptr_t)frames;
    *width = hw->width;
    *height = hw->height;
    *pool = hw->initial_pool_size;
    return true;
}

bool ffgraph_m_frames_begin(uint64_t out)
{
    avtext_print_section_header(ffgraph_media_out(out)->tfc, NULL, SECTION_ID_HWFRAMESCONTEXT);
    return true;
}

bool ffgraph_m_end(uint64_t out)
{
    avtext_print_section_footer(ffgraph_media_out(out)->tfc);
    return true;
}

bool ffgraph_m_hardware_ref(uint64_t link, uint64_t *ref, uint64_t *frames)
{
    AVBufferRef *hw = avfilter_link_get_hw_frames_ctx(ffgraph_media_link(link));
    *ref = (uintptr_t)hw;
    *frames = hw ? (uintptr_t)hw->data : 0;
    return true;
}

bool ffgraph_m_unref(uint64_t ref)
{
    AVBufferRef *hw = (AVBufferRef *)(uintptr_t)ref;
    av_buffer_unref(&hw);
    return true;
}

bool ffgraph_m_kind(uint64_t link, uint64_t *kind)
{
    *kind = ffgraph_media_link(link)->type;
    return true;
}

bool ffgraph_m_units(uint64_t out, uint64_t *show)
{
    *show = ffgraph_media_out(out)->tfc->opts.show_value_unit;
    return true;
}

bool ffgraph_m_size(uint64_t link, uint64_t *width, uint64_t *height)
{
    const AVFilterLink *l = ffgraph_media_link(link);
    *width = l->w;
    *height = l->h;
    return true;
}

bool ffgraph_m_size_text(uint64_t out, uint64_t width, uint64_t height)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    AVTextFormatContext *tfc = gpc->tfc;
    print_fmt("size", "%dx%d", (int)width, (int)height);
    return true;
}

bool ffgraph_m_pixel(uint64_t link, uint64_t *name)
{
    *name = (uintptr_t)av_get_pix_fmt_name(ffgraph_media_link(link)->format);
    return true;
}

bool ffgraph_m_pixel_pair(uint64_t out, uint64_t hw, uint64_t sw)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    AVTextFormatContext *tfc = gpc->tfc;
    print_fmt("format", "%s | %s", (const char *)(uintptr_t)hw, (const char *)(uintptr_t)sw);
    return true;
}

bool ffgraph_m_aspect(uint64_t out, uint64_t link)
{
    avtext_print_rational(ffgraph_media_out(out)->tfc, "sar", ffgraph_media_link(link)->sample_aspect_ratio, ':');
    return true;
}

bool ffgraph_m_colors(uint64_t link, uint64_t *has_range, uint64_t *range,
                      uint64_t *has_space, uint64_t *space)
{
    const AVFilterLink *l = ffgraph_media_link(link);
    *has_range = l->color_range != AVCOL_RANGE_UNSPECIFIED;
    *has_space = l->colorspace != AVCOL_SPC_UNSPECIFIED;
    *range = (uintptr_t)av_color_range_name(l->color_range);
    *space = (uintptr_t)av_color_space_name(l->colorspace);
    return true;
}

bool ffgraph_m_layout(uint64_t out, uint64_t link, uint64_t *channels, uint64_t *rate)
{
    char description[64];
    const AVFilterLink *l = ffgraph_media_link(link);
    av_channel_layout_describe(&l->ch_layout, description, sizeof(description));
    avtext_print_string(ffgraph_media_out(out)->tfc, "channel_layout", description, 0);
    *channels = l->ch_layout.nb_channels;
    *rate = l->sample_rate;
    return true;
}

bool ffgraph_m_khz(uint64_t out, uint64_t rate)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    AVTextFormatContext *tfc = gpc->tfc;
    print_fmt("sample_rate", "%d.1 kHz", (int)rate);
    return true;
}

bool ffgraph_m_clock(uint64_t out, uint64_t link)
{
    GraphPrintContext *gpc = ffgraph_media_out(out);
    AVTextFormatContext *tfc = gpc->tfc;
    AVRational tb = ffgraph_media_link(link)->time_base;
    print_fmt_opt("sample_rate", "%d/%d", tb.num, tb.den);
    return true;
}

static void print_hwdevicecontext(const GraphPrintContext *gpc, const AVHWDeviceContext *device)
{
    vive_ffmpeg_graph_device((uintptr_t)gpc, (uintptr_t)device);
}

static void print_link(GraphPrintContext *gpc, AVFilterLink *link)
{
    vive_ffmpeg_graph_link((uintptr_t)gpc, (uintptr_t)link);
}
