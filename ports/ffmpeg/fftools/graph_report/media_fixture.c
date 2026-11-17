/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include FFTOOLS_FIXTURE_UNIT
#include "libavfilter/filters.h"

/* The reporter observes hardware descriptors without initializing a device. */
static void link_observation(GraphPrintContext *gpc, FilterLink *link)
{
    const AVBufferRef *hw = link->hw_frames_ctx;
    int refs = hw ? av_buffer_get_ref_count(hw) : 0;
    avtext_print_section_header(gpc->tfc, NULL, SECTION_ID_FILTER_INPUT);
    print_link(gpc, &link->pub);
    avtext_print_section_footer(gpc->tfc);
    av_assert0(!hw || av_buffer_get_ref_count(hw) == refs);
}

int main(void)
{
    GraphPrintContext gpc = {0};
    AVBPrint report;
    AVTextFormatOptions opts = { .show_optional_fields = -1 };
    const AVTextFormatter *json = avtext_get_formatter_by_name("json");
    av_bprint_init(&report, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprint_init(&gpc.pbuf, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(!avtextwriter_create_buffer(&gpc.wctx, &report));
    av_assert0(!avtext_context_open(&gpc.tfc, json, gpc.wctx, NULL, sections,
                                    FF_ARRAY_ELEMS(sections), opts, NULL));

    const int chain[] = { SECTION_ID_ROOT, SECTION_ID_FILTERGRAPHS, SECTION_ID_FILTERGRAPH,
                          SECTION_ID_FILTERS, SECTION_ID_FILTER };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(chain); i++)
        avtext_print_section_header(gpc.tfc, NULL, chain[i]);

    AVHWDeviceContext device = { .type = AV_HWDEVICE_TYPE_VIDEOTOOLBOX };
    print_hwdevicecontext(&gpc, NULL);
    print_hwdevicecontext(&gpc, &device);
    avtext_print_section_header(gpc.tfc, NULL, SECTION_ID_FILTER_INPUTS);

    FilterLink link = { .pub = { .type = AVMEDIA_TYPE_VIDEO, .format = AV_PIX_FMT_NONE,
                                 .w = 17, .h = 19, .sample_aspect_ratio = {4, 3},
                                 .time_base = {1, 50}, .color_range = AVCOL_RANGE_JPEG,
                                 .colorspace = AVCOL_SPC_BT709 } };
    link_observation(&gpc, &link);
    link.hw_frames_ctx = av_buffer_allocz(sizeof(AVHWFramesContext));
    av_assert0(link.hw_frames_ctx);
    AVHWFramesContext *frames = (AVHWFramesContext *)link.hw_frames_ctx->data;
    frames->device_ctx = &device;
    frames->format = AV_PIX_FMT_VIDEOTOOLBOX;
    frames->sw_format = AV_PIX_FMT_GRAY8;
    frames->width = 32;
    frames->height = 24;
    frames->initial_pool_size = 6;
    link_observation(&gpc, &link);
    frames->format = AV_PIX_FMT_NONE;
    link_observation(&gpc, &link);
    frames->device_ctx = NULL;
    link_observation(&gpc, &link);
    av_buffer_unref(&link.hw_frames_ctx);

    gpc.tfc->opts.show_value_unit = 1;
    link.pub.type = AVMEDIA_TYPE_SUBTITLE;
    link_observation(&gpc, &link);
    link.pub.type = AVMEDIA_TYPE_AUDIO;
    link.pub.sample_rate = 44100;
    av_channel_layout_default(&link.pub.ch_layout, 2);
    link_observation(&gpc, &link);
    av_channel_layout_uninit(&link.pub.ch_layout);

    avtext_print_section_footer(gpc.tfc);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(chain); i++)
        avtext_print_section_footer(gpc.tfc);
    avtext_context_close(&gpc.tfc);
    avtextwriter_context_close(&gpc.wctx);
    fwrite(report.str, 1, report.len, stdout);
    av_bprint_finalize(&gpc.pbuf, NULL);
    av_bprint_finalize(&report, NULL);
    return 0;
}
