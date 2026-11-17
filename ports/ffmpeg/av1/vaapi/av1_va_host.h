/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_va_api.h"

typedef struct AV1VAJob {
    AVCodecContext *avctx;
    VADecPictureParameterBufferAV1 *parameters;
    const uint8_t *packet;
    uint32_t bytes;
} AV1VAJob;

static inline AV1VAJob *av1_va_job(uint64_t job)
{
    return (AV1VAJob *)(uintptr_t)job;
}
static inline AV1DecContext *av1_va_decoder(uint64_t job)
{
    return av1_va_job(job)->avctx->priv_data;
}
static inline VAAPIAV1DecContext *av1_va_device(uint64_t job)
{
    return av1_va_job(job)->avctx->internal->hwaccel_priv_data;
}
static inline VAAPIDecodePicture *av1_va_picture(uint64_t job)
{
    return av1_va_decoder(job)->cur_frame.hwaccel_picture_private;
}
static inline AVFrame **av1_va_slot(uint64_t job, uint64_t slot)
{
    VAAPIAV1DecContext *d = av1_va_device(job);
    return slot == AV1_NUM_REF_FRAMES ? &d->tmp_frame : &d->ref_tab[slot].frame;
}

bool VA_AV1_BAD_PROFILE(uint64_t job, uint64_t profile)
{
    av_log(av1_va_job(job)->avctx, AV_LOG_ERROR, "Couldn't get bit depth from profile:%d.\n", (int)profile);
    return true;
}
bool VA_AV1_HELD(uint64_t job, uint64_t slot, uint64_t *held)
{
    *held = !!(*av1_va_slot(job, slot))->buf[0];
    return true;
}
bool VA_AV1_UNREF(uint64_t job, uint64_t slot)
{
    av_frame_unref(*av1_va_slot(job, slot));
    return true;
}
bool VA_AV1_GET_GRAIN(uint64_t job, uint64_t *status)
{
    *status = ff_thread_get_buffer(av1_va_job(job)->avctx, av1_va_device(job)->tmp_frame,
                                   AV_GET_BUFFER_FLAG_REF);
    return true;
}
/* Scalar projection between FFmpeg's parsed syntax and the installed
 * libva bit fields. Surface supplies the derived flags and filter enums. */
bool VA_AV1_PREPARE(uint64_t job, uint64_t depth, uint64_t grain, uint64_t present,
                    uint64_t scale, uint64_t ry, uint64_t ru, uint64_t rv)
{
    AV1VAJob *j = av1_va_job(job);
    AV1DecContext *s = av1_va_decoder(job);
    const AV1RawSequenceHeader *seq = s->raw_seq;
    const AV1RawFrameHeader *frame_header = s->raw_frame_header;
    const AV1RawFilmGrainParams *film_grain = &s->cur_frame.film_grain;
    VAAPIDecodePicture *pic = av1_va_picture(job);
    pic->output_surface = ff_vaapi_get_surface_id(grain ? av1_va_device(job)->tmp_frame : s->cur_frame.f);
    *j->parameters = (VADecPictureParameterBufferAV1) {
        .profile                    = seq->seq_profile,
        .order_hint_bits_minus_1    = seq->order_hint_bits_minus_1,
        .bit_depth_idx              = depth,
        .matrix_coefficients        = seq->color_config.matrix_coefficients,
        .current_frame              = pic->output_surface,
        .current_display_picture    = ff_vaapi_get_surface_id(s->cur_frame.f),
        .frame_width_minus1         = frame_header->frame_width_minus_1,
        .frame_height_minus1        = frame_header->frame_height_minus_1,
        .primary_ref_frame          = frame_header->primary_ref_frame,
        .order_hint                 = frame_header->order_hint,
        .tile_cols                  = frame_header->tile_cols,
        .tile_rows                  = frame_header->tile_rows,
        .context_update_tile_id     = frame_header->context_update_tile_id,
        .superres_scale_denominator = scale,
        .interp_filter              = frame_header->interpolation_filter,
        .filter_level[0]            = frame_header->loop_filter_level[0],
        .filter_level[1]            = frame_header->loop_filter_level[1],
        .filter_level_u             = frame_header->loop_filter_level[2],
        .filter_level_v             = frame_header->loop_filter_level[3],
        .base_qindex                = frame_header->base_q_idx,
        .y_dc_delta_q               = frame_header->delta_q_y_dc,
        .u_dc_delta_q               = frame_header->delta_q_u_dc,
        .u_ac_delta_q               = frame_header->delta_q_u_ac,
        .v_dc_delta_q               = frame_header->delta_q_v_dc,
        .v_ac_delta_q               = frame_header->delta_q_v_ac,
        .cdef_damping_minus_3       = frame_header->cdef_damping_minus_3,
        .cdef_bits                  = frame_header->cdef_bits,
        .seq_info_fields.fields = {
            .still_picture              = seq->still_picture,
            .use_128x128_superblock     = seq->use_128x128_superblock,
            .enable_filter_intra        = seq->enable_filter_intra,
            .enable_intra_edge_filter   = seq->enable_intra_edge_filter,
            .enable_interintra_compound = seq->enable_interintra_compound,
            .enable_masked_compound     = seq->enable_masked_compound,
            .enable_dual_filter         = seq->enable_dual_filter,
            .enable_order_hint          = seq->enable_order_hint,
            .enable_jnt_comp            = seq->enable_jnt_comp,
            .enable_cdef                = seq->enable_cdef,
            .mono_chrome                = seq->color_config.mono_chrome,
            .color_range                = seq->color_config.color_range,
            .subsampling_x              = seq->color_config.subsampling_x,
            .subsampling_y              = seq->color_config.subsampling_y,
            .chroma_sample_position     = seq->color_config.chroma_sample_position,
            .film_grain_params_present  = present,
        },
        .seg_info.segment_info_fields.bits = {
            .enabled         = frame_header->segmentation_enabled,
            .update_map      = frame_header->segmentation_update_map,
            .temporal_update = frame_header->segmentation_temporal_update,
            .update_data     = frame_header->segmentation_update_data,
        },
        .film_grain_info = {
            .film_grain_info_fields.bits = {
                .apply_grain              = grain,
                .chroma_scaling_from_luma = film_grain->chroma_scaling_from_luma,
                .grain_scaling_minus_8    = film_grain->grain_scaling_minus_8,
                .ar_coeff_lag             = film_grain->ar_coeff_lag,
                .ar_coeff_shift_minus_6   = film_grain->ar_coeff_shift_minus_6,
                .grain_scale_shift        = film_grain->grain_scale_shift,
                .overlap_flag             = film_grain->overlap_flag,
                .clip_to_restricted_range = film_grain->clip_to_restricted_range,
            },
            .grain_seed    = film_grain->grain_seed,
            .num_y_points  = film_grain->num_y_points,
            .num_cb_points = film_grain->num_cb_points,
            .num_cr_points = film_grain->num_cr_points,
            .cb_mult       = film_grain->cb_mult,
            .cb_luma_mult  = film_grain->cb_luma_mult,
            .cb_offset     = film_grain->cb_offset,
            .cr_mult       = film_grain->cr_mult,
            .cr_luma_mult  = film_grain->cr_luma_mult,
            .cr_offset     = film_grain->cr_offset,
        },
        .pic_info_fields.bits = {
            .frame_type                   = frame_header->frame_type,
            .show_frame                   = frame_header->show_frame,
            .showable_frame               = frame_header->showable_frame,
            .error_resilient_mode         = frame_header->error_resilient_mode,
            .disable_cdf_update           = frame_header->disable_cdf_update,
            .allow_screen_content_tools   = frame_header->allow_screen_content_tools,
            .force_integer_mv             = s->cur_frame.force_integer_mv,
            .allow_intrabc                = frame_header->allow_intrabc,
            .use_superres                 = frame_header->use_superres,
            .allow_high_precision_mv      = frame_header->allow_high_precision_mv,
            .is_motion_mode_switchable    = frame_header->is_motion_mode_switchable,
            .use_ref_frame_mvs            = frame_header->use_ref_frame_mvs,
            .disable_frame_end_update_cdf = frame_header->disable_frame_end_update_cdf,
            .uniform_tile_spacing_flag    = frame_header->uniform_tile_spacing_flag,
            .allow_warped_motion          = frame_header->allow_warped_motion,
        },
        .loop_filter_info_fields.bits = {
            .sharpness_level        = frame_header->loop_filter_sharpness,
            .mode_ref_delta_enabled = frame_header->loop_filter_delta_enabled,
            .mode_ref_delta_update  = frame_header->loop_filter_delta_update,
        },
        .mode_control_fields.bits = {
            .delta_q_present_flag  = frame_header->delta_q_present,
            .log2_delta_q_res      = frame_header->delta_q_res,
            .delta_lf_present_flag = frame_header->delta_lf_present,
            .log2_delta_lf_res     = frame_header->delta_lf_res,
            .delta_lf_multi        = frame_header->delta_lf_multi,
            .tx_mode               = frame_header->tx_mode,
            .reference_select      = frame_header->reference_select,
            .reduced_tx_set_used   = frame_header->reduced_tx_set,
            .skip_mode_present     = frame_header->skip_mode_present,
        },
        .loop_restoration_fields.bits = {
            .yframe_restoration_type  = ry,
            .cbframe_restoration_type = ru,
            .crframe_restoration_type = rv,
            .lr_unit_shift            = frame_header->lr_unit_shift,
            .lr_uv_shift              = frame_header->lr_uv_shift,
        },
        .qmatrix_fields.bits = {
            .using_qmatrix = frame_header->using_qmatrix,
            .qm_y          = frame_header->qm_y,
            .qm_u          = frame_header->qm_u,
            .qm_v          = frame_header->qm_v,
        }
    };
    return true;
}

bool VA_AV1_CACHED(uint64_t job, uint64_t slot, uint64_t *valid)
{
    *valid = av1_va_device(job)->ref_tab[slot].valid;
    return true;
}
bool VA_AV1_BIND_REF(uint64_t job, uint64_t slot, uint64_t source)
{
    VASurfaceID surface = VA_INVALID_ID;
    if (source) {
        AVFrame *f = source == 1 ? av1_va_device(job)->ref_tab[slot].frame
                                : av1_va_decoder(job)->ref[slot].f;
        surface = f ? ff_vaapi_get_surface_id(f) : VA_INVALID_SURFACE;
    }
    av1_va_job(job)->parameters->ref_frame_map[slot] = surface;
    return true;
}

#define VA_AV1_COPY_ARRAY(source, dest) \
    vive_av1_va_copy((const uint8_t *)(source), sizeof(source), (uint8_t *)(dest), sizeof(dest))
#define VA_AV1_CDEF(component) \
    vive_av1_va_cdef(h->cdef_##component##_pri_strength, sizeof(h->cdef_##component##_pri_strength), \
                     h->cdef_##component##_sec_strength, sizeof(h->cdef_##component##_sec_strength), \
                     p->cdef_##component##_strengths, sizeof(p->cdef_##component##_strengths), h->cdef_bits)
#define VA_AV1_DIMENSION(field, count) \
    vive_av1_va_extents(h->field, sizeof(h->field), (uint8_t *)p->field, sizeof(p->field), h->count, HAVE_BIGENDIAN)

bool VA_AV1_ARRAYS(uint64_t job)
{
    VADecPictureParameterBufferAV1 *p = av1_va_job(job)->parameters;
    const AV1RawFrameHeader *h = av1_va_decoder(job)->raw_frame_header;
    return VA_AV1_COPY_ARRAY(h->ref_frame_idx, p->ref_frame_idx) &&
           VA_AV1_COPY_ARRAY(h->loop_filter_ref_deltas, p->ref_deltas) &&
           VA_AV1_COPY_ARRAY(h->loop_filter_mode_deltas, p->mode_deltas) &&
           VA_AV1_CDEF(y) && VA_AV1_CDEF(uv) &&
           VA_AV1_DIMENSION(width_in_sbs_minus_1, tile_cols) &&
           VA_AV1_DIMENSION(height_in_sbs_minus_1, tile_rows) &&
           vive_av1_va_segments((const uint8_t *)h->feature_enabled, sizeof(h->feature_enabled),
                                (const uint8_t *)h->feature_value, sizeof(h->feature_value),
                                p->seg_info.feature_mask, sizeof(p->seg_info.feature_mask),
                                (uint8_t *)p->seg_info.feature_data, sizeof(p->seg_info.feature_data), HAVE_BIGENDIAN);
}
#undef VA_AV1_CDEF
#undef VA_AV1_DIMENSION

bool VA_AV1_WARP(uint64_t job, uint64_t dest, uint64_t ref)
{
    VADecPictureParameterBufferAV1 *p = av1_va_job(job)->parameters;
    const AV1Frame *frame = &av1_va_decoder(job)->cur_frame;
    p->wm[dest].invalid = frame->gm_invalid[ref];
    p->wm[dest].wmtype = frame->gm_type[ref];
    return VA_AV1_COPY_ARRAY(frame->gm_params[ref], p->wm[dest].wmmat);
}
#undef VA_AV1_COPY_ARRAY

bool VA_AV1_GRAIN_PLANE(uint64_t job, uint64_t plane)
{
    VAFilmGrainStructAV1 *out = &av1_va_job(job)->parameters->film_grain_info;
    const AV1RawFilmGrainParams *in = &av1_va_decoder(job)->cur_frame.film_grain;
#define VA_AV1_GRAIN(c) \
    vive_av1_va_grain_plane(in->point_##c##_value, sizeof(in->point_##c##_value), \
                            in->point_##c##_scaling, sizeof(in->point_##c##_scaling), \
                            in->ar_coeffs_##c##_plus_128, sizeof(in->ar_coeffs_##c##_plus_128), \
                            out->point_##c##_value, sizeof(out->point_##c##_value), \
                            out->point_##c##_scaling, sizeof(out->point_##c##_scaling), \
                            (uint8_t *)out->ar_coeffs_##c, sizeof(out->ar_coeffs_##c), in->num_##c##_points)
    switch (plane) {
    case 0: return VA_AV1_GRAIN(y);
    case 1: return VA_AV1_GRAIN(cb);
    default: return VA_AV1_GRAIN(cr);
    }
#undef VA_AV1_GRAIN
}

bool VA_AV1_PICTURE_BUFFER(uint64_t job, uint64_t *status)
{
    AV1VAJob *j = av1_va_job(job);
    *status = ff_vaapi_decode_make_param_buffer(j->avctx, av1_va_picture(job),
                                                 VAPictureParameterBufferType, j->parameters, sizeof(*j->parameters));
    return true;
}
bool VA_AV1_CANCEL(uint64_t job)
{
    ff_vaapi_decode_cancel(av1_va_job(job)->avctx, av1_va_picture(job));
    return true;
}
bool VA_AV1_ALLOC(uint64_t job, uint64_t slot, uint64_t *status)
{
    AVFrame **frame = av1_va_slot(job, slot);
    *frame = av_frame_alloc();
    *status = *frame ? 0 : AVERROR(ENOMEM);
    return true;
}
bool VA_AV1_FREE(uint64_t job, uint64_t slot)
{
    av_frame_free(av1_va_slot(job, slot));
    return true;
}
bool VA_AV1_FREE_SLICES(uint64_t job)
{
    av_freep(&av1_va_device(job)->slice_params);
    return true;
}
bool VA_AV1_INIT(uint64_t job, uint64_t *status)
{
    *status = ff_vaapi_decode_init(av1_va_job(job)->avctx);
    return true;
}
bool VA_AV1_UNINIT(uint64_t job, uint64_t *status)
{
    *status = ff_vaapi_decode_uninit(av1_va_job(job)->avctx);
    return true;
}
bool VA_AV1_ISSUE(uint64_t job, uint64_t *status)
{
    *status = ff_vaapi_decode_issue(av1_va_job(job)->avctx, av1_va_picture(job));
    return true;
}
bool VA_AV1_REF_GRAIN(uint64_t job, uint64_t slot, uint64_t *status)
{
    VAAPIAV1DecContext *d = av1_va_device(job);
    *status = av_frame_ref(d->ref_tab[slot].frame, d->tmp_frame);
    return true;
}
bool VA_AV1_MARK(uint64_t job, uint64_t slot, uint64_t valid)
{
    av1_va_device(job)->ref_tab[slot].valid = valid;
    return true;
}
bool VA_AV1_GROW(uint64_t job, uint64_t count, uint64_t *status)
{
    VAAPIAV1DecContext *d = av1_va_device(job);
    VASliceParameterBufferAV1 *params = av_realloc_array(d->slice_params, count, sizeof(*params));
    if (params) {
        d->slice_params = params;
        d->nb_slice_params = count;
        *status = 0;
    } else {
        d->nb_slice_params = 0;
        *status = AVERROR(ENOMEM);
    }
    return true;
}
bool VA_AV1_SLICE_PARAM(uint64_t job, uint64_t dest, uint64_t index, uint64_t first, uint64_t last)
{
    const TileGroupInfo *tile = &av1_va_decoder(job)->tile_group_info[index];
    av1_va_device(job)->slice_params[dest] = (VASliceParameterBufferAV1) {
        .slice_data_size = tile->tile_size, .slice_data_offset = tile->tile_offset,
        .slice_data_flag = VA_SLICE_DATA_FLAG_ALL, .tile_row = tile->tile_row,
        .tile_column = tile->tile_column, .tg_start = first, .tg_end = last,
    };
    return true;
}
bool VA_AV1_SLICE_BUFFER(uint64_t job, uint64_t count, uint64_t *status)
{
    AV1VAJob *j = av1_va_job(job);
    VAAPIAV1DecContext *d = av1_va_device(job);
    *status = ff_vaapi_decode_make_slice_buffer(j->avctx, av1_va_picture(job), d->slice_params,
                                                count, sizeof(*d->slice_params), j->packet, j->bytes);
    return true;
}

static av_cold int vaapi_av1_decode_init(AVCodecContext *avctx)
{
    AV1VAJob job = { .avctx = avctx };
    uint64_t status;
    return vive_av1_va_open((uintptr_t)&job, &status) ? (int)status : AVERROR_BUG;
}
static av_cold int vaapi_av1_decode_uninit(AVCodecContext *avctx)
{
    AV1VAJob job = { .avctx = avctx };
    uint64_t status;
    return vive_av1_va_close((uintptr_t)&job, &status) ? (int)status : AVERROR_BUG;
}
static int vaapi_av1_start_frame(AVCodecContext *avctx, const AVBufferRef *ref,
                                 const uint8_t *data, uint32_t size)
{
    AV1DecContext *s = avctx->priv_data;
    const AV1RawSequenceHeader *seq = s->raw_seq;
    const AV1RawFrameHeader *h = s->raw_frame_header;
    VADecPictureParameterBufferAV1 parameters = { 0 };
    AV1VAJob job = { .avctx = avctx, .parameters = &parameters };
    uint64_t status;
    return vive_av1_va_start((uintptr_t)&job, seq->seq_profile, seq->color_config.high_bitdepth,
                             seq->color_config.twelve_bit, !!(avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN),
                             s->cur_frame.film_grain.apply_grain, seq->film_grain_params_present, h->use_superres,
                             h->coded_denom, h->lr_type[0], h->lr_type[1], h->lr_type[2], h->frame_type,
                             h->show_frame, &status) ? (int)status : AVERROR_BUG;
}
static int vaapi_av1_end_frame(AVCodecContext *avctx)
{
    const AV1DecContext *s = avctx->priv_data;
    AV1VAJob job = { .avctx = avctx };
    uint64_t status;
    return vive_av1_va_end((uintptr_t)&job, !!(avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN),
                           s->cur_frame.film_grain.apply_grain, s->raw_frame_header->refresh_frame_flags,
                           &status) ? (int)status : AVERROR_BUG;
}
static int vaapi_av1_decode_slice(AVCodecContext *avctx, const uint8_t *bytes, uint32_t size)
{
    const AV1DecContext *s = avctx->priv_data;
    VAAPIAV1DecContext *d = avctx->internal->hwaccel_priv_data;
    AV1VAJob job = { .avctx = avctx, .packet = bytes, .bytes = size };
    uint64_t status;
    return vive_av1_va_slice((uintptr_t)&job, s->tg_start, s->tg_end, d->nb_slice_params,
                             &status) ? (int)status : AVERROR_BUG;
}
