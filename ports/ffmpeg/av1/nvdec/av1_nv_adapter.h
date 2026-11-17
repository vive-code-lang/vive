/* SPDX-License-Identifier: LGPL-2.1-or-later
 * AV1 NVDEC parameter projection. Copyright (c) 2020 Timo Rothenpieler. */
#include "av1_nv_api.h"

typedef struct ViveNVAV1Job {
    AVCodecContext *avctx;
    const AV1DecContext *s;
    NVDECContext *nv;
    const uint8_t *packet;
} ViveNVAV1Job;

static inline ViveNVAV1Job *nv_job(uint64_t key)
{
    return (ViveNVAV1Job *)(uintptr_t)key;
}

static inline CUVIDAV1PICPARAMS *nv_params(ViveNVAV1Job *j)
{
    return &j->nv->pic_params.CodecSpecific.av1;
}

bool ff_vive_av1_nv_open(uint64_t key, uint64_t grain, uint64_t *status)
{
    ViveNVAV1Job *j = nv_job(key);
    *status = ff_nvdec_start_frame_sep_ref(j->avctx, j->s->cur_frame.f, grain);
    return true;
}

bool ff_vive_av1_nv_base(uint64_t key, uint64_t mb_width, uint64_t mb_height,
                         uint64_t reference, uint64_t intra, uint64_t depth,
                         uint64_t fgs, uint64_t grain, uint64_t skip0, uint64_t skip1,
                         uint64_t luma_unit, uint64_t uv_unit)
{
    ViveNVAV1Job *j = nv_job(key);
    const AV1DecContext *s = j->s;
    const AV1RawSequenceHeader *seq = s->raw_seq;
    const AV1RawFrameHeader *frame_header = s->raw_frame_header;
    const AV1RawFilmGrainParams *film_grain = &s->cur_frame.film_grain;
    AVFrame *cur_frame = s->cur_frame.f;
    FrameDecodeData *fdd = cur_frame->private_ref;
    NVDECFrame *cf = fdd->hwaccel_priv;
    CUVIDPICPARAMS *pp = &j->nv->pic_params;
    *pp = (CUVIDPICPARAMS) {
        .PicWidthInMbs     = mb_width,
        .FrameHeightInMbs  = mb_height,
        .CurrPicIdx        = cf->idx,
        .ref_pic_flag      = reference,
        .intra_pic_flag    = intra,

        .CodecSpecific.av1 = {
            .width  = cur_frame->width,
            .height = cur_frame->height,

            .frame_offset = frame_header->order_hint,
            .decodePicIdx = cf->ref_idx,

            /* Sequence Header */
            .profile                    = seq->seq_profile,
            .use_128x128_superblock     = seq->use_128x128_superblock,
            .subsampling_x              = seq->color_config.subsampling_x,
            .subsampling_y              = seq->color_config.subsampling_y,
            .mono_chrome                = seq->color_config.mono_chrome,
            .bit_depth_minus8           = depth,
            .enable_filter_intra        = seq->enable_filter_intra,
            .enable_intra_edge_filter   = seq->enable_intra_edge_filter,
            .enable_interintra_compound = seq->enable_interintra_compound,
            .enable_masked_compound     = seq->enable_masked_compound,
            .enable_dual_filter         = seq->enable_dual_filter,
            .enable_order_hint          = seq->enable_order_hint,
            .order_hint_bits_minus1     = seq->order_hint_bits_minus_1,
            .enable_jnt_comp            = seq->enable_jnt_comp,
            .enable_superres            = seq->enable_superres,
            .enable_cdef                = seq->enable_cdef,
            .enable_restoration         = seq->enable_restoration,
            .enable_fgs                 = fgs,

            /* Frame Header */
            .frame_type                   = frame_header->frame_type,
            .show_frame                   = frame_header->show_frame,
            .disable_cdf_update           = frame_header->disable_cdf_update,
            .allow_screen_content_tools   = frame_header->allow_screen_content_tools,
            .force_integer_mv             = s->cur_frame.force_integer_mv,
            .coded_denom                  = frame_header->coded_denom,
            .allow_intrabc                = frame_header->allow_intrabc,
            .allow_high_precision_mv      = frame_header->allow_high_precision_mv,
            .interp_filter                = frame_header->interpolation_filter,
            .switchable_motion_mode       = frame_header->is_motion_mode_switchable,
            .use_ref_frame_mvs            = frame_header->use_ref_frame_mvs,
            .disable_frame_end_update_cdf = frame_header->disable_frame_end_update_cdf,
            .delta_q_present              = frame_header->delta_q_present,
            .delta_q_res                  = frame_header->delta_q_res,
            .using_qmatrix                = frame_header->using_qmatrix,
            .coded_lossless               = s->cur_frame.coded_lossless,
            .use_superres                 = frame_header->use_superres,
            .tx_mode                      = frame_header->tx_mode,
            .reference_mode               = frame_header->reference_select,
            .allow_warped_motion          = frame_header->allow_warped_motion,
            .reduced_tx_set               = frame_header->reduced_tx_set,
            .skip_mode                    = frame_header->skip_mode_present,

            /* Tiling Info */
            .num_tile_cols          = frame_header->tile_cols,
            .num_tile_rows          = frame_header->tile_rows,
            .context_update_tile_id = frame_header->context_update_tile_id,

            /* CDEF */
            .cdef_damping_minus_3 = frame_header->cdef_damping_minus_3,
            .cdef_bits            = frame_header->cdef_bits,

            /* SkipModeFrames */
            .SkipModeFrame0 = skip0,
            .SkipModeFrame1 = skip1,

            /* QP Information */
            .base_qindex     = frame_header->base_q_idx,
            .qp_y_dc_delta_q = frame_header->delta_q_y_dc,
            .qp_u_dc_delta_q = frame_header->delta_q_u_dc,
            .qp_v_dc_delta_q = frame_header->delta_q_v_dc,
            .qp_u_ac_delta_q = frame_header->delta_q_u_ac,
            .qp_v_ac_delta_q = frame_header->delta_q_v_ac,
            .qm_y            = frame_header->qm_y,
            .qm_u            = frame_header->qm_u,
            .qm_v            = frame_header->qm_v,

            /* Segmentation */
            .segmentation_enabled         = frame_header->segmentation_enabled,
            .segmentation_update_map      = frame_header->segmentation_update_map,
            .segmentation_update_data     = frame_header->segmentation_update_data,
            .segmentation_temporal_update = frame_header->segmentation_temporal_update,

            /* Loopfilter */
            .loop_filter_level[0]       = frame_header->loop_filter_level[0],
            .loop_filter_level[1]       = frame_header->loop_filter_level[1],
            .loop_filter_level_u        = frame_header->loop_filter_level[2],
            .loop_filter_level_v        = frame_header->loop_filter_level[3],
            .loop_filter_sharpness      = frame_header->loop_filter_sharpness,
            .loop_filter_delta_enabled  = frame_header->loop_filter_delta_enabled,
            .loop_filter_delta_update   = frame_header->loop_filter_delta_update,
            .loop_filter_mode_deltas[0] = frame_header->loop_filter_mode_deltas[0],
            .loop_filter_mode_deltas[1] = frame_header->loop_filter_mode_deltas[1],
            .delta_lf_present           = frame_header->delta_lf_present,
            .delta_lf_res               = frame_header->delta_lf_res,
            .delta_lf_multi             = frame_header->delta_lf_multi,

            /* Restoration */



            .lr_unit_size[0] = luma_unit,
            .lr_unit_size[1] = uv_unit,
            .lr_unit_size[2] = uv_unit,

            /* Reference Frames */
            .temporal_layer_id = s->cur_frame.temporal_id,
            .spatial_layer_id  = s->cur_frame.spatial_id,

            /* Film Grain Params */
            .apply_grain              = grain,
            .overlap_flag             = film_grain->overlap_flag,
            .scaling_shift_minus8     = film_grain->grain_scaling_minus_8,
            .chroma_scaling_from_luma = film_grain->chroma_scaling_from_luma,
            .ar_coeff_lag             = film_grain->ar_coeff_lag,
            .ar_coeff_shift_minus6    = film_grain->ar_coeff_shift_minus_6,
            .grain_scale_shift        = film_grain->grain_scale_shift,
            .clip_to_restricted_range = film_grain->clip_to_restricted_range,
            .num_y_points             = film_grain->num_y_points,
            .num_cb_points            = film_grain->num_cb_points,
            .num_cr_points            = film_grain->num_cr_points,
            .random_seed              = film_grain->grain_seed,
            .cb_mult                  = film_grain->cb_mult,
            .cb_luma_mult             = film_grain->cb_luma_mult,
            .cb_offset                = film_grain->cb_offset,
            .cr_mult                  = film_grain->cr_mult,
            .cr_luma_mult             = film_grain->cr_luma_mult,
            .cr_offset                = film_grain->cr_offset
        }
    };
    return true;
}

bool ff_vive_av1_nv_arrays(uint64_t key)
{
    ViveNVAV1Job *j = nv_job(key);
    const AV1RawFrameHeader *h = j->s->raw_frame_header;
    CUVIDAV1PICPARAMS *p = nv_params(j);
    memcpy(p->segmentation_feature_data, h->feature_value, sizeof(p->segmentation_feature_data));
    memcpy(p->loop_filter_ref_deltas, h->loop_filter_ref_deltas, sizeof(p->loop_filter_ref_deltas));
    return vive_av1_nv_extents(h->width_in_sbs_minus_1, sizeof(h->width_in_sbs_minus_1),
                               (uint8_t *)p->tile_widths, sizeof(p->tile_widths), h->tile_cols, HAVE_BIGENDIAN)
        && vive_av1_nv_extents(h->height_in_sbs_minus_1, sizeof(h->height_in_sbs_minus_1),
                               (uint8_t *)p->tile_heights, sizeof(p->tile_heights), h->tile_rows, HAVE_BIGENDIAN)
        && vive_av1_nv_cdef(h->cdef_y_pri_strength, sizeof(h->cdef_y_pri_strength),
                            h->cdef_y_sec_strength, sizeof(h->cdef_y_sec_strength),
                            p->cdef_y_strength, sizeof(p->cdef_y_strength), h->cdef_bits)
        && vive_av1_nv_cdef(h->cdef_uv_pri_strength, sizeof(h->cdef_uv_pri_strength),
                            h->cdef_uv_sec_strength, sizeof(h->cdef_uv_sec_strength),
                            p->cdef_uv_strength, sizeof(p->cdef_uv_strength), h->cdef_bits)
        && vive_av1_nv_segments(&h->feature_enabled[0][0], sizeof(h->feature_enabled),
                                p->segmentation_feature_mask, sizeof(p->segmentation_feature_mask));
}

bool ff_vive_av1_nv_restoration_type(uint64_t key, uint64_t plane, uint64_t *raw)
{
    *raw = nv_job(key)->s->raw_frame_header->lr_type[plane];
    return true;
}

bool ff_vive_av1_nv_restoration(uint64_t key, uint64_t plane, uint64_t kind)
{
    nv_params(nv_job(key))->lr_type[plane] = kind;
    return true;
}

bool ff_vive_av1_nv_map(uint64_t key, uint64_t slot)
{
    ViveNVAV1Job *j = nv_job(key);
    nv_params(j)->ref_frame_map[slot] = ff_nvdec_get_ref_idx(j->s->ref[slot].f);
    return true;
}

bool ff_vive_av1_nv_primary_index(uint64_t key, uint64_t primary, uint64_t *mapped)
{
    ViveNVAV1Job *j = nv_job(key);
    *mapped = nv_params(j)->ref_frame_map[j->s->raw_frame_header->ref_frame_idx[primary]];
    return true;
}

bool ff_vive_av1_nv_primary(uint64_t key, uint64_t mapped)
{
    nv_params(nv_job(key))->primary_ref_frame = mapped;
    return true;
}

bool ff_vive_av1_nv_motion(uint64_t key, uint64_t position, uint64_t *present)
{
    *present = nv_job(key)->s->raw_frame_header->is_global[position];
    return true;
}

bool ff_vive_av1_nv_bind(uint64_t key, uint64_t named, uint64_t position, uint64_t invalid)
{
    ViveNVAV1Job *j = nv_job(key);
    CUVIDAV1PICPARAMS *p = nv_params(j);
    int slot = j->s->raw_frame_header->ref_frame_idx[named];
    AVFrame *frame = j->s->ref[slot].f;
    p->ref_frame[named].index = p->ref_frame_map[slot];
    p->ref_frame[named].width = frame ? frame->width : 0;
    p->ref_frame[named].height = frame ? frame->height : 0;
    p->global_motion[named].invalid = invalid;
    p->global_motion[named].wmtype = j->s->cur_frame.gm_type[position];
    memcpy(p->global_motion[named].wmmat, j->s->cur_frame.gm_params[position],
           sizeof(p->global_motion[named].wmmat));
    return true;
}

bool ff_vive_av1_nv_grain(uint64_t key)
{
    ViveNVAV1Job *j = nv_job(key);
    const AV1RawFilmGrainParams *g = &j->s->cur_frame.film_grain;
    CUVIDAV1PICPARAMS *p = nv_params(j);
#define NV_GRAIN_PLANE(c) \
    vive_av1_nv_grain_plane(g->point_##c##_value, sizeof(g->point_##c##_value), \
                            g->point_##c##_scaling, sizeof(g->point_##c##_scaling), \
                            g->ar_coeffs_##c##_plus_128, sizeof(g->ar_coeffs_##c##_plus_128), \
                            &p->scaling_points_##c[0][0], sizeof(p->scaling_points_##c), \
                            (uint8_t *)p->ar_coeffs_##c, sizeof(p->ar_coeffs_##c), HAVE_BIGENDIAN)
    return NV_GRAIN_PLANE(y) && NV_GRAIN_PLANE(cb) && NV_GRAIN_PLANE(cr);
#undef NV_GRAIN_PLANE
}

static int nvdec_av1_start_frame(AVCodecContext *avctx, const AVBufferRef *buffer_ref,
                                 const uint8_t *buffer, uint32_t size)
{
    ViveNVAV1Job j = { avctx, avctx->priv_data, avctx->internal->hwaccel_priv_data, buffer };
    const AV1RawSequenceHeader *seq = j.s->raw_seq;
    const AV1RawFrameHeader *h = j.s->raw_frame_header;
    const AV1Frame *f = &j.s->cur_frame;
    uint64_t status;
    if (!vive_av1_nv_begin((uintptr_t)&j, f->f->width, f->f->height, seq->seq_profile,
                           seq->color_config.high_bitdepth, seq->color_config.twelve_bit,
                           h->frame_type, h->refresh_frame_flags,
                           !!(avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN),
                           seq->film_grain_params_present, f->film_grain.apply_grain, h->skip_mode_present,
                           f->skip_mode_frame_idx[0], f->skip_mode_frame_idx[1],
                           h->lr_unit_shift, h->lr_uv_shift, h->primary_ref_frame, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

bool ff_vive_av1_nv_reserve_offsets(uint64_t key, uint64_t count, uint64_t *status)
{
    NVDECContext *nv = nv_job(key)->nv;
    nv->nb_slices = count;
    void *p = av_fast_realloc(nv->slice_offsets, &nv->slice_offsets_allocated,
                              count * 2 * sizeof(*nv->slice_offsets));
    if (p)
        nv->slice_offsets = p;
    *status = p ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_av1_nv_borrow(uint64_t key, uint64_t size)
{
    ViveNVAV1Job *j = nv_job(key);
    j->nv->bitstream = j->packet;
    j->nv->bitstream_len = size;
    return true;
}

bool ff_vive_av1_nv_append(uint64_t key, uint64_t base, uint64_t size, uint64_t *status)
{
    ViveNVAV1Job *j = nv_job(key);
    NVDECContext *nv = j->nv;
    void *p = av_fast_realloc(nv->bitstream_internal, &nv->bitstream_allocated, base + size);
    if (p) {
        nv->bitstream = nv->bitstream_internal = p;
        memcpy(nv->bitstream_internal + base, j->packet, size);
    }
    *status = p ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_av1_nv_tile(uint64_t key, uint64_t index, uint64_t *offset, uint64_t *length)
{
    const AV1DecContext *s = nv_job(key)->s;
    *offset = s->tile_group_info[index].tile_offset;
    *length = s->tile_group_info[index].tile_size;
    return true;
}

bool ff_vive_av1_nv_put_range(uint64_t key, uint64_t index, uint64_t begin, uint64_t end)
{
    unsigned *offsets = nv_job(key)->nv->slice_offsets + index * 2;
    offsets[0] = begin;
    offsets[1] = end;
    return true;
}

bool ff_vive_av1_nv_publish(uint64_t key, uint64_t length)
{
    nv_job(key)->nv->bitstream_len = length;
    return true;
}

static int nvdec_av1_decode_slice(AVCodecContext *avctx, const uint8_t *buffer, uint32_t size)
{
    ViveNVAV1Job j = { avctx, avctx->priv_data, avctx->internal->hwaccel_priv_data, buffer };
    const AV1RawFrameHeader *h = j.s->raw_frame_header;
    uint64_t status;
    if (!vive_av1_nv_slice((uintptr_t)&j, h->tile_cols, h->tile_rows, j.s->tg_start,
                           j.s->tg_end, j.nv->bitstream_len, size, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
