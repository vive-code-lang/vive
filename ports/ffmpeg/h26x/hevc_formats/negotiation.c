/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "config_components.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/internal.h"
#include "libavutil/intmath.h"
#include "libavutil/pixdesc.h"
#include "libavutil/stereo3d.h"

typedef struct Observation {
    int64_t offered[12], fields[32];
    unsigned count, id_count, pos_count, allocations, id_storage, pos_storage, ids[2], pos[2];
} Observation;

static Observation *out;
static unsigned capability_mask, fail_at, pick;

static void *export_storage(size_t n, size_t size)
{
    return ++out->allocations == fail_at ? NULL : av_calloc(n, size);
}

static int choose(AVCodecContext *c, const enum AVPixelFormat *list)
{
    while (list[out->count] != AV_PIX_FMT_NONE) {
        out->offered[out->count] = list[out->count];
        out->count++;
    }
    if (pick == 0)
        return AVERROR(EINVAL);
    return list[(pick - 1) % out->count];
}

static int sar(AVCodecContext *c, AVRational value)
{
    c->sample_aspect_ratio = value;
    return 0;
}

#define av_calloc export_storage
#define ff_get_format choose
#define ff_set_sar sar
#define get_format stock_format
#define map_to_alpha_format stock_alpha_map
#define setup_multilayer stock_setup
#define ff_hevc_is_alpha_video stock_alpha
#define export_multilayer stock_views
#define export_stream_params stock_stream
#define export_stream_params_from_sei stock_sei
#include "stock_formats.inc"
#undef get_format
#undef map_to_alpha_format
#undef setup_multilayer
#undef ff_hevc_is_alpha_video
#undef export_multilayer
#undef export_stream_params
#undef export_stream_params_from_sei
#include "hevc_formats_adapter.h"
#include "hevc_stream_metadata.h"
#undef av_calloc

static void negotiate(unsigned n, unsigned family, unsigned alpha, int checked, Observation *result)
{
    AVCodecContext codec = { 0 };
    HEVCContext *s = av_mallocz(sizeof(*s));
    HEVCSPS sps = { 0 };
    HEVCVPS vps = { 0 };
    int requested[] = { 0, 0 };
    s->avctx = &codec;
    s->vps = &vps;
    sps.vps = &vps;
    vps.nb_layers = n % 5 == 0 ? 1 : 2;
    vps.layer_id_in_nuh[1] = 6;
    vps.scalability_mask_flag = alpha ? HEVC_SCALABILITY_AUXILIARY : 0;
    vps.view_id[0] = n % 3;
    vps.view_id[1] = 7;
    s->sei.tdrdi.num_ref_displays = n % 3;
    s->sei.tdrdi.left_view_id[0] = n % 2 ? vps.view_id[0] : 88;
    s->sei.tdrdi.right_view_id[0] = vps.view_id[1];
    s->view_ids = requested;
    s->nb_view_ids = n % 3;
    requested[0] = (int[]){ -1, -2, 99, vps.view_id[0], 7 }[n % 5];
    requested[1] = 7;
    sps.pix_fmt = family < FF_ARRAY_ELEMS(hevc_software_formats) ? hevc_software_formats[family] : AV_PIX_FMT_GRAY8;
    sps.width = 128;
    sps.height = 64;
    sps.output_window.left_offset = n % 5;
    sps.output_window.bottom_offset = n % 3;
    sps.max_sub_layers = 1;
    sps.temporal_layer[0].num_reorder_pics = n % 8;
    sps.ptl.general_ptl.profile_idc = 4;
    sps.ptl.general_ptl.level_idc = 120;
    sps.vui.common.sar = (AVRational){ 4, 3 };
    sps.vui.common.video_signal_type_present_flag = n & 1;
    sps.vui.common.video_full_range_flag = n >> 1 & 1;
    sps.vui.common.colour_description_present_flag = n >> 2 & 1;
    sps.vui.common.colour_primaries = 9;
    sps.vui.common.transfer_characteristics = 16;
    sps.vui.common.matrix_coeffs = 9;
    sps.chroma_format_idc = n % 4;
    sps.vui.common.chroma_loc_info_present_flag = n >> 3 & 1;
    sps.vui.common.chroma_sample_loc_type_top_field = n % 8;
    vps.vps_timing_info_present_flag = n >> 4 & 1;
    vps.vps_num_units_in_tick = n % 7 ? 1001 : 0;
    vps.vps_time_scale = 24000;
    sps.vui.vui_timing_info_present_flag = n >> 5 & 1;
    sps.vui.vui_num_units_in_tick = 0x90000000;
    sps.vui.vui_time_scale = 0xf0000000;
    s->sei.common.alternative_transfer.present = n >> 6 & 1;
    s->sei.common.alternative_transfer.preferred_transfer_characteristics = n % 25;
    s->sei.common.aom_film_grain.enable = n & 1;
    out = result;
    fail_at = n % 11 == 0 ? 1 + n % 2 : 0;
    pick = n % 13;
    if (checked) {
        export_stream_params(s, &sps);
        export_stream_params_from_sei(s);
        FFViveHevcFormats job = { .s = s, .sps = &sps, .vps = &vps, .capabilities = capability_mask };
        uint64_t status;
        if (!vive_hevc_select_format((uintptr_t)&job, &status))
            abort();
        out->fields[0] = (int32_t)status;
    } else {
        stock_stream(s, &sps);
        stock_sei(s);
        out->fields[0] = (int32_t)stock_format(s, &sps);
    }
    int64_t fields[] = { codec.pix_fmt, codec.width, codec.height, codec.coded_width, codec.coded_height,
                         codec.has_b_frames, codec.profile, codec.level, codec.sample_aspect_ratio.num,
                         codec.sample_aspect_ratio.den, codec.color_range, codec.color_primaries,
                         codec.color_trc, codec.colorspace, codec.chroma_sample_location,
                         codec.framerate.num, codec.framerate.den, s->layers_active_decode, s->layers_active_output };
    memcpy(out->fields + 1, fields, sizeof(fields));
    out->id_count = s->nb_view_ids_available;
    out->pos_count = s->nb_view_pos_available;
    out->id_storage = s->view_ids_available != NULL;
    out->pos_storage = s->view_pos_available != NULL;
    if (out->id_storage)
        memcpy(out->ids, s->view_ids_available, vps.nb_layers * sizeof(unsigned));
    if (out->pos_storage)
        memcpy(out->pos, s->view_pos_available, vps.nb_layers * sizeof(unsigned));
    av_freep(&s->view_ids_available);
    av_freep(&s->view_pos_available);
    av_free(s);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    unsigned count = 0;
    for (unsigned mask = 0; mask < 256; mask++) {
        capability_mask = (mask & 1) | (mask & 2 ? 6 : 0) | ((mask & ~3U) << 1);
        for (unsigned family = 0; family <= FF_ARRAY_ELEMS(hevc_software_formats); family++)
            for (unsigned alpha = 0; alpha < 2; alpha++) {
                Observation stock = { 0 }, surface = { 0 };
                negotiate(count, family, alpha, 0, &stock);
                negotiate(count, family, alpha, 1, &surface);
                if (memcmp(&stock, &surface, sizeof(stock))) {
                    fprintf(stderr, "mask %u, format %u, alpha %u, status %d/%d, choices %u/%u\n",
                            mask, family, alpha, (int)stock.fields[0], (int)surface.fields[0], stock.count, surface.count);
                    return 1;
                }
                count++;
            }
    }
    printf("%u format offers, view selections and metadata states matched stock\n", count);
    return 0;
}
