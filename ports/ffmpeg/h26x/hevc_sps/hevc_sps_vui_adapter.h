/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_sps.h>
#include <h26x_bit_context.h>

typedef struct ViveVUI {
    GetBitContext *gb;
    AVCodecContext *avctx;
    HEVCSPS *sps;
    VUI saved_vui;
} ViveVUI;

static inline ViveVUI *vui_job(uint64_t job) { return (ViveVUI *)(uintptr_t)job; }

bool ff_vive_vui_common(uint64_t job, uint64_t *signal, uint64_t *full, uint64_t *colour,
                        uint64_t *rgb, uint64_t *format, uint64_t *pos)
{
    ViveVUI *j = vui_job(job);
    H2645VUI *v = &j->sps->vui.common;
    ff_h2645_decode_common_vui_params(j->gb, v, j->avctx);
    *signal = v->video_signal_type_present_flag;
    *full = v->video_full_range_flag;
    *colour = v->colour_description_present_flag;
    *rgb = v->matrix_coeffs == AVCOL_SPC_RGB;
    *format = j->sps->pix_fmt;
    *pos = get_bits_count(j->gb);
    return true;
}

bool ff_vive_vui_format(uint64_t symbol, uint64_t *fmt)
{
    static const enum AVPixelFormat names[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_GBRP,
        AV_PIX_FMT_YUV444P10, AV_PIX_FMT_GBRP10, AV_PIX_FMT_YUV444P12, AV_PIX_FMT_GBRP12,
    };
    *fmt = names[symbol];
    return true;
}

bool ff_vive_vui_set_format(uint64_t job, uint64_t fmt)
{
    vui_job(job)->sps->pix_fmt = fmt;
    return true;
}

bool ff_vive_vui_save(uint64_t job)
{
    ViveVUI *j = vui_job(job);
    memcpy(&j->saved_vui, &j->sps->vui, sizeof(j->saved_vui));
    return true;
}

bool ff_vive_vui_restore(uint64_t job)
{
    ViveVUI *j = vui_job(job);
    memcpy(&j->sps->vui, &j->saved_vui, sizeof(j->saved_vui));
    return true;
}

bool ff_vive_vui_picture_flags(uint64_t job, uint64_t neutral, uint64_t field, uint64_t frame)
{
    VUI *v = &vui_job(job)->sps->vui;
    v->neutra_chroma_indication_flag = neutral;
    v->field_seq_flag = field;
    v->frame_field_info_present_flag = frame;
    return true;
}

#define VUI_SETTER(name, field)                         \
    bool ff_vive_vui_##name(uint64_t job, uint64_t value) \
    { vui_job(job)->sps->vui.field = value; return true; }
VUI_SETTER(window_flag, default_display_window_flag)
VUI_SETTER(timing_flag, vui_timing_info_present_flag)
VUI_SETTER(prop_flag, vui_poc_proportional_to_timing_flag)
VUI_SETTER(ticks, vui_num_ticks_poc_diff_one_minus1)
VUI_SETTER(hrd_flag, vui_hrd_parameters_present_flag)
VUI_SETTER(restrict_flag, bitstream_restriction_flag)
#undef VUI_SETTER

bool ff_vive_vui_display(uint64_t job, uint64_t left, uint64_t right, uint64_t top, uint64_t bottom)
{
    vui_job(job)->sps->vui.def_disp_win = (HEVCWindow){ .left_offset = left, .right_offset = right,
                                                       .top_offset = top, .bottom_offset = bottom };
    return true;
}

bool ff_vive_vui_rate(uint64_t job, uint64_t tick, uint64_t rate)
{
    VUI *v = &vui_job(job)->sps->vui;
    v->vui_num_units_in_tick = tick;
    v->vui_time_scale = rate;
    return true;
}

bool ff_vive_vui_hrd(uint64_t job, uint64_t pos, uint64_t *next)
{
    ViveVUI *j = vui_job(job);
    ff_vive_h26x_at(j->gb, pos);
    decode_hrd(j->gb, 1, &j->sps->hdr, j->sps->max_sub_layers);
    *next = get_bits_count(j->gb);
    return true;
}

bool ff_vive_vui_restrictions(uint64_t job, uint64_t tiles, uint64_t mv, uint64_t refs,
                              uint64_t spatial, uint64_t bytes, uint64_t bits,
                              uint64_t horizontal, uint64_t vertical)
{
    VUI *v = &vui_job(job)->sps->vui;
    v->tiles_fixed_structure_flag = tiles;
    v->motion_vectors_over_pic_boundaries_flag = mv;
    v->restricted_ref_pic_lists_flag = refs;
    v->min_spatial_segmentation_idc = spatial;
    v->max_bytes_per_pic_denom = bytes;
    v->max_bits_per_min_cu_denom = bits;
    v->log2_max_mv_length_horizontal = horizontal;
    v->log2_max_mv_length_vertical = vertical;
    return true;
}

bool ff_vive_vui_log(uint64_t job, uint64_t event)
{
    ViveVUI *j = vui_job(job);
    VUI *v = &j->sps->vui;
    switch (event) {
    case 0: av_log(j->avctx, AV_LOG_WARNING, "Invalid default display window\n"); break;
    case 1: av_log(j->avctx, AV_LOG_DEBUG,
                   "discarding vui default display window, original values are l:%u r:%u t:%u b:%u\n",
                   v->def_disp_win.left_offset, v->def_disp_win.right_offset,
                   v->def_disp_win.top_offset, v->def_disp_win.bottom_offset); break;
    case 2: av_log(j->avctx, AV_LOG_WARNING, "Strange VUI timing information, retrying...\n"); break;
    case 3: av_log(j->avctx, AV_LOG_INFO, "Retry got %"PRIu32"/%"PRIu32" fps\n",
                   v->vui_time_scale, v->vui_num_units_in_tick); break;
    case 4: av_log(j->avctx, AV_LOG_WARNING,
                   "Strange VUI bitstream restriction information, retrying from timing information...\n"); break;
    case 5: av_log(j->avctx, AV_LOG_WARNING, "Overread in VUI, retrying from timing information...\n"); break;
    }
    return true;
}

static void decode_vui(GetBitContext *gb, AVCodecContext *avctx, int apply_defdispwin, HEVCSPS *sps)
{
    ViveVUI job = { .gb = gb, .avctx = avctx, .sps = sps };
    FFViveH26xBits input = ff_vive_h26x_bits(gb);
    uint64_t next;
    if (vive_hevc_vui(input.data, input.bytes, (uintptr_t)&job, sps->chroma_format_idc,
                      apply_defdispwin, avctx->flags2 & AV_CODEC_FLAG2_IGNORE_CROP,
                      input.end, input.limit, &next))
        ff_vive_h26x_at(gb, next);
}
