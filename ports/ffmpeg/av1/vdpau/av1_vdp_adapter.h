/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Derived from FFmpeg vdpau_av1.c, Copyright (c) 2022 Manoj Gupta Bonda. */
#include "av1_vdp_api.h"

typedef struct VdpAV1Job {
    AVCodecContext *avctx;
    AV1DecContext *s;
    struct vdpau_picture_context *pic;
    const uint8_t *buffer;
    uint32_t size;
} VdpAV1Job;

static VdpAV1Job vdp_av1_job(AVCodecContext *avctx, const uint8_t *buf, uint32_t size)
{
    AV1DecContext *s = avctx->priv_data;
    return (VdpAV1Job){ avctx, s, s->cur_frame.hwaccel_picture_private, buf, size };
}

static VdpAV1Job *av1v(uint64_t raw) { return (VdpAV1Job *)(uintptr_t)raw; }
static VdpPictureInfoAV1 *av1v_info(uint64_t raw) { return &av1v(raw)->pic->info.av1; }

bool ff_vive_a1v_base(uint64_t raw, uint64_t depth, uint64_t skip0, uint64_t skip1,
                     uint64_t luma, uint64_t chroma)
{
    VdpAV1Job *job = av1v(raw);
    const AV1DecContext *s = job->s;
    const AV1RawSequenceHeader *seq = s->raw_seq;
    const AV1RawFrameHeader *frame_header = s->raw_frame_header;
    const AV1RawFilmGrainParams *film_grain = &s->cur_frame.film_grain;
    VdpPictureInfoAV1 *info = av1v_info(raw);
    info->width = job->avctx->width;
    info->height = job->avctx->height;

    info->frame_offset = frame_header->order_hint;

    /* Sequence Header */
    info->profile                    = seq->seq_profile;
    info->use_128x128_superblock     = seq->use_128x128_superblock;
    info->subsampling_x              = seq->color_config.subsampling_x;
    info->subsampling_y              = seq->color_config.subsampling_y;
    info->mono_chrome                = seq->color_config.mono_chrome;
    info->bit_depth_minus8           = depth;
    info->enable_filter_intra        = seq->enable_filter_intra;
    info->enable_intra_edge_filter   = seq->enable_intra_edge_filter;
    info->enable_interintra_compound = seq->enable_interintra_compound;
    info->enable_masked_compound     = seq->enable_masked_compound;
    info->enable_dual_filter         = seq->enable_dual_filter;
    info->enable_order_hint          = seq->enable_order_hint;
    info->order_hint_bits_minus1     = seq->order_hint_bits_minus_1;
    info->enable_jnt_comp            = seq->enable_jnt_comp;
    info->enable_superres            = seq->enable_superres;
    info->enable_cdef                = seq->enable_cdef;
    info->enable_restoration         = seq->enable_restoration;
    info->enable_fgs                 = seq->film_grain_params_present;

    /* Frame Header */
    info->frame_type                   = frame_header->frame_type;
    info->show_frame                   = frame_header->show_frame;
    info->disable_cdf_update           = frame_header->disable_cdf_update;
    info->allow_screen_content_tools   = frame_header->allow_screen_content_tools;
    info->force_integer_mv             = s->cur_frame.force_integer_mv;
    info->coded_denom                  = frame_header->coded_denom;
    info->allow_intrabc                = frame_header->allow_intrabc;
    info->allow_high_precision_mv      = frame_header->allow_high_precision_mv;
    info->interp_filter                = frame_header->interpolation_filter;
    info->switchable_motion_mode       = frame_header->is_motion_mode_switchable;
    info->use_ref_frame_mvs            = frame_header->use_ref_frame_mvs;
    info->disable_frame_end_update_cdf = frame_header->disable_frame_end_update_cdf;
    info->delta_q_present              = frame_header->delta_q_present;
    info->delta_q_res                  = frame_header->delta_q_res;
    info->using_qmatrix                = frame_header->using_qmatrix;
    info->coded_lossless               = s->cur_frame.coded_lossless;
    info->use_superres                 = frame_header->use_superres;
    info->tx_mode                      = frame_header->tx_mode;
    info->reference_mode               = frame_header->reference_select;
    info->allow_warped_motion          = frame_header->allow_warped_motion;
    info->reduced_tx_set               = frame_header->reduced_tx_set;
    info->skip_mode                    = frame_header->skip_mode_present;

    /* Tiling Info */
    info->num_tile_cols          = frame_header->tile_cols;
    info->num_tile_rows          = frame_header->tile_rows;
    info->context_update_tile_id = frame_header->context_update_tile_id;

    /* CDEF */
    info->cdef_damping_minus_3 = frame_header->cdef_damping_minus_3;
    info->cdef_bits            = frame_header->cdef_bits;

    /* SkipModeFrames */
    info->SkipModeFrame0 = skip0;
    info->SkipModeFrame1 = skip1;

    /* QP Information */
    info->base_qindex     = frame_header->base_q_idx;
    info->qp_y_dc_delta_q = frame_header->delta_q_y_dc;
    info->qp_u_dc_delta_q = frame_header->delta_q_u_dc;
    info->qp_v_dc_delta_q = frame_header->delta_q_v_dc;
    info->qp_u_ac_delta_q = frame_header->delta_q_u_ac;
    info->qp_v_ac_delta_q = frame_header->delta_q_v_ac;
    info->qm_y            = frame_header->qm_y;
    info->qm_u            = frame_header->qm_u;
    info->qm_v            = frame_header->qm_v;

    /* Segmentation */
    info->segmentation_enabled         = frame_header->segmentation_enabled;
    info->segmentation_update_map      = frame_header->segmentation_update_map;
    info->segmentation_update_data     = frame_header->segmentation_update_data;
    info->segmentation_temporal_update = frame_header->segmentation_temporal_update;

    /* Loopfilter */
    info->loop_filter_level[0]       = frame_header->loop_filter_level[0];
    info->loop_filter_level[1]       = frame_header->loop_filter_level[1];
    info->loop_filter_level_u        = frame_header->loop_filter_level[2];
    info->loop_filter_level_v        = frame_header->loop_filter_level[3];
    info->loop_filter_sharpness      = frame_header->loop_filter_sharpness;
    info->loop_filter_delta_enabled  = frame_header->loop_filter_delta_enabled;
    info->loop_filter_delta_update   = frame_header->loop_filter_delta_update;
    info->loop_filter_mode_deltas[0] = frame_header->loop_filter_mode_deltas[0];
    info->loop_filter_mode_deltas[1] = frame_header->loop_filter_mode_deltas[1];
    info->delta_lf_present           = frame_header->delta_lf_present;
    info->delta_lf_res               = frame_header->delta_lf_res;
    info->delta_lf_multi             = frame_header->delta_lf_multi;

    /* Restoration */
    info->lr_unit_size[0] = luma;
    info->lr_unit_size[1] = chroma;
    info->lr_unit_size[2] = chroma;

    /* Reference Frames */
    info->temporal_layer_id = s->cur_frame.temporal_id;
    info->spatial_layer_id  = s->cur_frame.spatial_id;

    /* Film Grain Params */
    info->apply_grain              = film_grain->apply_grain;
    info->overlap_flag             = film_grain->overlap_flag;
    info->scaling_shift_minus8     = film_grain->grain_scaling_minus_8;
    info->chroma_scaling_from_luma = film_grain->chroma_scaling_from_luma;
    info->ar_coeff_lag             = film_grain->ar_coeff_lag;
    info->ar_coeff_shift_minus6    = film_grain->ar_coeff_shift_minus_6;
    info->grain_scale_shift        = film_grain->grain_scale_shift;
    info->clip_to_restricted_range = film_grain->clip_to_restricted_range;
    info->num_y_points             = film_grain->num_y_points;
    info->num_cb_points            = film_grain->num_cb_points;
    info->num_cr_points            = film_grain->num_cr_points;
    info->random_seed              = film_grain->grain_seed;
    info->cb_mult                  = film_grain->cb_mult;
    info->cb_luma_mult             = film_grain->cb_luma_mult;
    info->cb_offset                = film_grain->cb_offset;
    info->cr_mult                  = film_grain->cr_mult;
    info->cr_luma_mult             = film_grain->cr_luma_mult;
    info->cr_offset                = film_grain->cr_offset;

    return true;
}

#define A1V_INPUT(a) (const uint8_t *)(a), sizeof(a)
#define A1V_OUTPUT(a) (uint8_t *)(a), sizeof(a)

bool ff_vive_a1v_arrays(uint64_t raw)
{
    const AV1RawFrameHeader *f = av1v(raw)->s->raw_frame_header;
    VdpPictureInfoAV1 *info = av1v_info(raw);
    memcpy(info->segmentation_feature_data, f->feature_value, sizeof(info->segmentation_feature_data));
    for (int i = 0; i < AV1_NUM_REF_FRAMES; i++)
        info->loop_filter_ref_deltas[i] = f->loop_filter_ref_deltas[i];

    return vive_av1_vdp_extents(A1V_INPUT(f->width_in_sbs_minus_1), A1V_OUTPUT(info->tile_widths), f->tile_cols, HAVE_BIGENDIAN)
        && vive_av1_vdp_extents(A1V_INPUT(f->height_in_sbs_minus_1), A1V_OUTPUT(info->tile_heights), f->tile_rows, HAVE_BIGENDIAN)
        && vive_av1_vdp_cdef(A1V_INPUT(f->cdef_y_pri_strength), A1V_INPUT(f->cdef_y_sec_strength),
                             A1V_OUTPUT(info->cdef_y_strength), f->cdef_bits)
        && vive_av1_vdp_cdef(A1V_INPUT(f->cdef_uv_pri_strength), A1V_INPUT(f->cdef_uv_sec_strength),
                             A1V_OUTPUT(info->cdef_uv_strength), f->cdef_bits)
        && vive_av1_vdp_segments(A1V_INPUT(f->feature_enabled), A1V_OUTPUT(info->segmentation_feature_mask));
}

bool ff_vive_a1v_noise(uint64_t raw)
{
    const AV1RawFilmGrainParams *g = &av1v(raw)->s->cur_frame.film_grain;
    VdpPictureInfoAV1 *info = av1v_info(raw);
#define GRAIN(k) vive_av1_vdp_grain_plane(A1V_INPUT(g->point_##k##_value), A1V_INPUT(g->point_##k##_scaling), \
                                          A1V_INPUT(g->ar_coeffs_##k##_plus_128), A1V_OUTPUT(info->scaling_points_##k), \
                                          A1V_OUTPUT(info->ar_coeffs_##k), HAVE_BIGENDIAN)
    return GRAIN(y) && GRAIN(cb) && GRAIN(cr);
#undef GRAIN
}
#undef A1V_INPUT
#undef A1V_OUTPUT

bool ff_vive_a1v_lr(uint64_t raw, uint64_t plane, uint64_t *kind)
{
    *kind = av1v(raw)->s->raw_frame_header->lr_type[plane];
    return true;
}

bool ff_vive_a1v_set_lr(uint64_t raw, uint64_t plane, uint64_t kind)
{
    av1v_info(raw)->lr_type[plane] = kind;
    return true;
}

bool ff_vive_a1v_surface(uint64_t raw, uint64_t index, uint64_t *id)
{
    AVFrame *frame = av1v(raw)->s->ref[index].f;
    *id = frame ? ff_vdpau_get_surface_id(frame) : 0;
    return true;
}

bool ff_vive_a1v_ref(uint64_t raw, uint64_t index, uint64_t id)
{
    av1v_info(raw)->ref_frame_map[index] = id;
    return true;
}

bool ff_vive_a1v_primary(uint64_t raw, uint64_t name, uint64_t *id)
{
    *id = av1v_info(raw)->ref_frame_map[av1v(raw)->s->raw_frame_header->ref_frame_idx[name]];
    return true;
}

bool ff_vive_a1v_set_primary(uint64_t raw, uint64_t id)
{
    av1v_info(raw)->primary_ref_frame = id;
    return true;
}

bool ff_vive_a1v_motion(uint64_t raw, uint64_t index, uint64_t *present)
{
    *present = av1v(raw)->s->raw_frame_header->is_global[index];
    return true;
}

bool ff_vive_a1v_named(uint64_t raw, uint64_t name, uint64_t index, uint64_t invalid)
{
    VdpPictureInfoAV1 *info = av1v_info(raw);
    const AV1DecContext *s = av1v(raw)->s;
    int slot = s->raw_frame_header->ref_frame_idx[name];
    const AVFrame *ref = s->ref[slot].f;
    info->ref_frame[name].index = info->ref_frame_map[slot];
    info->ref_frame[name].width = ref ? ref->width : 0;
    info->ref_frame[name].height = ref ? ref->height : 0;
    info->global_motion[name].invalid = invalid;
    info->global_motion[name].wmtype = s->cur_frame.gm_type[index];
    memcpy(info->global_motion[name].wmmat, s->cur_frame.gm_params[index], 6 * sizeof(int32_t));
    return true;
}

bool ff_vive_a1v_fragment_size(uint64_t raw, uint64_t index, uint64_t *size)
{
    *size = av1v(raw)->pic->bitstream_buffers[index].bitstream_bytes;
    return true;
}

bool ff_vive_a1v_tile(uint64_t raw, uint64_t index, uint64_t *offset, uint64_t *size)
{
    const AV1DecContext *s = av1v(raw)->s;
    *offset = s->tile_group_info[index].tile_offset;
    *size = s->tile_group_info[index].tile_size;
    return true;
}

bool ff_vive_a1v_tile_range(uint64_t raw, uint64_t index, uint64_t start, uint64_t end)
{
    VdpPictureInfoAV1 *info = av1v_info(raw);
    info->tile_info[index * 2] = start;
    info->tile_info[index * 2 + 1] = end;
    return true;
}

bool ff_vive_a1v_open(uint64_t raw, uint64_t profile, uint64_t level, uint64_t *rc)
{
    *rc = ff_vdpau_common_init((AVCodecContext *)(uintptr_t)raw, profile, level);
    return true;
}

bool ff_vive_a1v_start(uint64_t raw, uint64_t *rc)
{
    VdpAV1Job *job = av1v(raw);
    *rc = ff_vdpau_common_start_frame(job->pic, job->buffer, job->size);
    return true;
}

bool ff_vive_a1v_append(uint64_t raw, uint64_t *rc)
{
    VdpAV1Job *job = av1v(raw);
    *rc = ff_vdpau_add_buffer(job->pic, job->buffer, job->size);
    return true;
}

bool ff_vive_a1v_finish(uint64_t raw, uint64_t *rc)
{
    VdpAV1Job *job = av1v(raw);
    *rc = ff_vdpau_common_end_frame(job->avctx, job->s->cur_frame.f, job->pic);
    return true;
}

static int vdpau_av1_start_frame(AVCodecContext *avctx, const AVBufferRef *ref,
                                 const uint8_t *buf, uint32_t size)
{
    VdpAV1Job job = vdp_av1_job(avctx, buf, size);
    const AV1RawFrameHeader *f = job.s->raw_frame_header;
    const AV1RawSequenceHeader *seq = job.s->raw_seq;
    uint64_t rc;
    if (!vive_av1_vdp_begin((uintptr_t)&job, !!av_pix_fmt_desc_get(avctx->sw_pix_fmt), AV_PIX_FMT_NONE,
                            seq->seq_profile, seq->color_config.high_bitdepth, seq->color_config.twelve_bit,
                            f->skip_mode_present, job.s->cur_frame.skip_mode_frame_idx[0],
                            job.s->cur_frame.skip_mode_frame_idx[1], f->lr_unit_shift, f->lr_uv_shift,
                            f->primary_ref_frame, job.s->cur_frame.film_grain.apply_grain, VDP_INVALID_HANDLE, &rc))
        return AVERROR_BUG;
    return (int)rc;
}

static int vdpau_av1_decode_slice(AVCodecContext *avctx, const uint8_t *buf, uint32_t size)
{
    VdpAV1Job job = vdp_av1_job(avctx, buf, size);
    const AV1RawFrameHeader *f = job.s->raw_frame_header;
    uint64_t rc;
    if (!vive_av1_vdp_slice((uintptr_t)&job, f->tile_cols * f->tile_rows, job.s->tg_start, job.s->tg_end,
                            job.pic->bitstream_buffers_used, &rc))
        return AVERROR_BUG;
    return (int)rc;
}

static int vdpau_av1_end_frame(AVCodecContext *avctx)
{
    VdpAV1Job job = vdp_av1_job(avctx, NULL, 0);
    uint64_t rc;
    return vive_av1_vdp_end((uintptr_t)&job, &rc) ? (int)rc : AVERROR_BUG;
}

static av_cold int vdpau_av1_init(AVCodecContext *avctx)
{
    uint64_t rc;
    if (!vive_av1_vdp_open((uintptr_t)avctx, avctx->profile, (uint32_t)avctx->level,
                           VDP_DECODER_PROFILE_AV1_MAIN, VDP_DECODER_PROFILE_AV1_HIGH,
                           VDP_DECODER_PROFILE_AV1_PROFESSIONAL, AVERROR(ENOTSUP), &rc))
        return AVERROR_BUG;
    return (int)rc;
}
