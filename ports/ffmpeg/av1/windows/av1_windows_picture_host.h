/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_WINDOWS_PICTURE_HOST_H
#define VIVE_AV1_WINDOWS_PICTURE_HOST_H
#include "av1_windows_picture_api.h"

typedef struct AV1DXPictureJob {
    const AVCodecContext *avctx;
    AVDXVAContext *dx;
} AV1DXPictureJob;

/* The packed picture is defined by DXVA, including its reserved bytes. */
_Static_assert(sizeof(DXVA_PicParams_AV1) == 912, "DXVA AV1 picture layout");
_Static_assert(sizeof(DXVA_PicEntry_AV1) == 36, "DXVA AV1 reference layout");
_Static_assert(offsetof(DXVA_PicParams_AV1, film_grain) == 746, "DXVA AV1 grain layout");
_Static_assert(AV_CODEC_EXPORT_DATA_FILM_GRAIN == 8, "AV1 external grain flag");

bool ff_vive_av1_dx_field(uint64_t handle, uint64_t field, uint64_t i, uint64_t k, uint64_t *out)
{
    const AV1DXPictureJob *job = (void *)(uintptr_t)handle;
    const AV1DecContext *decoder = job->avctx->priv_data;
    const AV1RawSequenceHeader *seq = decoder->raw_seq;
    const AV1RawFrameHeader *frame = decoder->raw_frame_header;
    const AV1RawFilmGrainParams *grain = &decoder->cur_frame.film_grain;
    switch (field) {
    case 0: *out = job->avctx->width; break;
    case 1: *out = job->avctx->height; break;
    case 2: *out = seq->max_frame_width_minus_1; break;
    case 3: *out = seq->max_frame_height_minus_1; break;
    case 4: *out = frame->use_superres; break;
    case 5: *out = frame->coded_denom; break;
    case 6: *out = seq->seq_profile; break;
    case 7: *out = seq->color_config.high_bitdepth; break;
    case 8: *out = seq->color_config.twelve_bit; break;
    case 9: *out = frame->tile_cols; break;
    case 10: *out = frame->tile_rows; break;
    case 11: *out = frame->context_update_tile_id; break;
    case 12: *out = frame->width_in_sbs_minus_1[i]; break;
    case 13: *out = frame->height_in_sbs_minus_1[i]; break;
    case 14: *out = job->avctx->export_side_data; break;
    case 15: *out = seq->film_grain_params_present; break;
    case 16: *out = seq->use_128x128_superblock; break;
    case 17: *out = seq->enable_intra_edge_filter; break;
    case 18: *out = seq->enable_interintra_compound; break;
    case 19: *out = seq->enable_masked_compound; break;
    case 20: *out = frame->allow_warped_motion; break;
    case 21: *out = seq->enable_dual_filter; break;
    case 22: *out = seq->enable_jnt_comp; break;
    case 23: *out = frame->allow_screen_content_tools; break;
    case 24: *out = decoder->cur_frame.force_integer_mv; break;
    case 25: *out = seq->enable_cdef; break;
    case 26: *out = seq->enable_restoration; break;
    case 27: *out = frame->allow_intrabc; break;
    case 28: *out = frame->allow_high_precision_mv; break;
    case 29: *out = frame->is_motion_mode_switchable; break;
    case 30: *out = seq->enable_filter_intra; break;
    case 31: *out = frame->disable_frame_end_update_cdf; break;
    case 32: *out = frame->disable_cdf_update; break;
    case 33: *out = frame->reference_select; break;
    case 34: *out = frame->skip_mode_present; break;
    case 35: *out = frame->reduced_tx_set; break;
    case 36: *out = frame->tx_mode; break;
    case 37: *out = frame->use_ref_frame_mvs; break;
    case 38: *out = seq->enable_ref_frame_mvs; break;
    case 39: *out = frame->frame_type; break;
    case 40: *out = frame->show_frame; break;
    case 41: *out = frame->showable_frame; break;
    case 42: *out = seq->color_config.subsampling_x; break;
    case 43: *out = seq->color_config.subsampling_y; break;
    case 44: *out = seq->color_config.mono_chrome; break;
    case 45: *out = frame->primary_ref_frame; break;
    case 46: *out = frame->order_hint; break;
    case 47: *out = seq->enable_order_hint; break;
    case 48: *out = seq->order_hint_bits_minus_1; break;
    case 49: *out = frame->ref_frame_idx[i]; break;
    case 50: *out = decoder->cur_frame.gm_invalid[i]; break;
    case 51: *out = decoder->cur_frame.gm_type[i]; break;
    case 52: *out = decoder->cur_frame.gm_params[i][k]; break;
    case 53: *out = frame->loop_filter_level[i]; break;
    case 54: *out = frame->loop_filter_sharpness; break;
    case 55: *out = frame->delta_lf_res; break;
    case 56: *out = frame->loop_filter_delta_enabled; break;
    case 57: *out = frame->loop_filter_delta_update; break;
    case 58: *out = frame->delta_lf_multi; break;
    case 59: *out = frame->delta_lf_present; break;
    case 60: *out = frame->loop_filter_ref_deltas[i]; break;
    case 61: *out = frame->loop_filter_mode_deltas[i]; break;
    case 62: *out = frame->lr_type[i]; break;
    case 63: *out = frame->lr_unit_shift; break;
    case 64: *out = frame->lr_uv_shift; break;
    case 65: *out = frame->delta_q_present; break;
    case 66: *out = frame->delta_q_res; break;
    case 67: *out = frame->base_q_idx; break;
    case 68: *out = frame->delta_q_y_dc; break;
    case 69: *out = frame->delta_q_u_dc; break;
    case 70: *out = frame->delta_q_v_dc; break;
    case 71: *out = frame->delta_q_u_ac; break;
    case 72: *out = frame->delta_q_v_ac; break;
    case 73: *out = frame->using_qmatrix; break;
    case 74: *out = frame->qm_y; break;
    case 75: *out = frame->qm_u; break;
    case 76: *out = frame->qm_v; break;
    case 77: *out = frame->cdef_damping_minus_3; break;
    case 78: *out = frame->cdef_bits; break;
    case 79: *out = frame->cdef_y_pri_strength[i]; break;
    case 80: *out = frame->cdef_y_sec_strength[i]; break;
    case 81: *out = frame->cdef_uv_pri_strength[i]; break;
    case 82: *out = frame->cdef_uv_sec_strength[i]; break;
    case 83: *out = frame->interpolation_filter; break;
    case 84: *out = frame->segmentation_enabled; break;
    case 85: *out = frame->segmentation_update_map; break;
    case 86: *out = frame->segmentation_update_data; break;
    case 87: *out = frame->segmentation_temporal_update; break;
    case 88: *out = frame->feature_value[i][k]; break;
    case 89: *out = grain->apply_grain; break;
    case 90: *out = seq->color_config.matrix_coefficients; break;
    case 91: *out = grain->grain_scaling_minus_8; break;
    case 92: *out = grain->chroma_scaling_from_luma; break;
    case 93: *out = grain->ar_coeff_lag; break;
    case 94: *out = grain->ar_coeff_shift_minus_6; break;
    case 95: *out = grain->grain_scale_shift; break;
    case 96: *out = grain->overlap_flag; break;
    case 97: *out = grain->clip_to_restricted_range; break;
    case 98: *out = grain->grain_seed; break;
    case 99: *out = grain->num_y_points; break;
    case 100: *out = grain->num_cb_points; break;
    case 101: *out = grain->num_cr_points; break;
    case 102: *out = grain->cb_mult; break;
    case 103: *out = grain->cb_luma_mult; break;
    case 104: *out = grain->cr_mult; break;
    case 105: *out = grain->cr_luma_mult; break;
    case 106: *out = grain->cb_offset; break;
    case 107: *out = grain->cr_offset; break;
    case 108: *out = grain->point_y_value[i]; break;
    case 109: *out = grain->point_y_scaling[i]; break;
    case 110: *out = grain->ar_coeffs_y_plus_128[i]; break;
    case 111: *out = grain->point_cb_value[i]; break;
    case 112: *out = grain->point_cb_scaling[i]; break;
    case 113: *out = grain->ar_coeffs_cb_plus_128[i]; break;
    case 114: *out = grain->point_cr_value[i]; break;
    case 115: *out = grain->point_cr_scaling[i]; break;
    case 116: *out = grain->ar_coeffs_cr_plus_128[i]; break;
    default: return false;
    }
    return true;
}

bool ff_vive_av1_dx_ref(uint64_t handle, uint64_t index, uint64_t *present,
                       uint64_t *width, uint64_t *height)
{
    const AV1DXPictureJob *job = (void *)(uintptr_t)handle;
    const AV1DecContext *h = job->avctx->priv_data;
    const AVFrame *frame = h->ref[index].f;
    *present = !!frame;
    *width = frame ? frame->width : 0;
    *height = frame ? frame->height : 0;
    return true;
}

bool ff_vive_av1_dx_surface(uint64_t handle, uint64_t index, uint64_t current, uint64_t *surface)
{
    const AV1DXPictureJob *job = (void *)(uintptr_t)handle;
    const AV1DecContext *h = job->avctx->priv_data;
    AVFrame *f = current ? h->cur_frame.f : h->ref[index].f;
    *surface = f ? ff_dxva2_get_surface_index(job->avctx, job->dx, f, current) : 255;
    return true;
}

int ff_dxva2_av1_fill_picture_parameters(const AVCodecContext *avctx, AVDXVAContext *ctx,
                                        DXVA_PicParams_AV1 *picture)
{
    AV1DXPictureJob job = { avctx, ctx };
    const AV1DecContext *h = avctx->priv_data;
    return vive_av1_dx_picture((uintptr_t)&job, &h->raw_frame_header->feature_enabled[0][0],
                              sizeof(h->raw_frame_header->feature_enabled),
                              (uint8_t *)picture, sizeof(*picture)) ? 0 : -1;
}
#endif
