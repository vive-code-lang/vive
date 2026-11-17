/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_sps.h"

typedef struct VVCSequenceDerivation {
    VVCParamSets *ps;
    AVCodecContext *c;
    const H266RawSPS *raw;
    VVCSPS *sps;
} VVCSequenceDerivation;

static av_always_inline VVCSequenceDerivation *vss(uint64_t job)
{
    return (VVCSequenceDerivation *)(uintptr_t)job;
}

static void vss_free(AVRefStructOpaque opaque, void *object)
{
    VVCSPS *s = object;
    av_refstruct_unref(&s->r);
}

bool ff_vive_vss_history(uint64_t job, uint64_t id, uint64_t *exists, uint64_t *identical, uint64_t *used, uint64_t *sequence)
{
    VVCSequenceDerivation *j = vss(job);
    VVCContext *d = vss(job)->c->priv_data;
    const VVCSPS *old = j->ps->sps_list[id];
    *exists = old != NULL;
    *identical = old && old->r == j->raw;
    *used = j->ps->sps_id_used; *sequence = d->seq_decode;
    return true;
}

bool ff_vive_vss_equal(uint64_t job, uint64_t id, uint64_t *same)
{
    VVCSequenceDerivation *j = vss(job);
    *same = !memcmp(j->ps->sps_list[id]->r, j->raw, sizeof(*j->raw));
    return true;
}

bool ff_vive_vss_reset(uint64_t job, uint64_t seq)
{
    VVCSequenceDerivation *j = vss(job);
    VVCContext *d = vss(job)->c->priv_data;
    j->ps->sps_id_used = 0; d->seq_decode = seq;
    return true;
}

bool ff_vive_vss_mark(uint64_t job, uint64_t mask)
{
    VVCSequenceDerivation *j = vss(job);
    j->ps->sps_id_used = mask;
    return true;
}

bool ff_vive_vss_new(uint64_t job, uint64_t *ok)
{
    VVCSequenceDerivation *j = vss(job);
    j->sps = av_refstruct_alloc_ext(sizeof(*j->sps), 0, NULL, vss_free);
    *ok = j->sps != NULL;
    if (j->sps) av_refstruct_replace(&j->sps->r, j->raw);
    return true;
}

bool ff_vive_vss_discard(uint64_t job)
{
    VVCSequenceDerivation *j = vss(job);
    av_refstruct_unref(&j->sps);
    return true;
}

bool ff_vive_vss_install(uint64_t job, uint64_t id)
{
    VVCSequenceDerivation *j = vss(job);
    av_refstruct_unref(&j->ps->sps_list[id]);
    j->ps->sps_list[id] = j->sps;
    return true;
}

bool ff_vive_vss_depth(uint64_t job, uint64_t *extra, uint64_t *extended, uint64_t *chroma, uint64_t *old_format)
{
    const H266RawSPS *r = vss(job)->raw;
    VVCSPS *s = vss(job)->sps;
    *extra = r->sps_bitdepth_minus8;
    *extended = r->sps_extended_precision_flag;
    *chroma = r->sps_chroma_format_idc;
    *old_format = s->pix_fmt;
    return true;
}

bool ff_vive_vss_set_depth(uint64_t job, uint64_t bits, uint64_t offset, uint64_t range)
{
    VVCSPS *s = vss(job)->sps;
    s->bit_depth = bits; s->qp_bd_offset = offset; s->log2_transform_range = range;
    return true;
}

bool ff_vive_vss_unsupported(uint64_t job)
{
    VVCSequenceDerivation *j = vss(job);
    av_log(j->c, AV_LOG_ERROR, "The following bit-depths are currently specified: 8, 10, 12 bits, "
    "chroma_format_idc is %d, depth is %d\n", j->raw->sps_chroma_format_idc, j->sps->bit_depth);
    return true;
}

bool ff_vive_vss_format(uint64_t job, uint64_t i, uint64_t *out)
{
    static const enum AVPixelFormat formats[] = {
    AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
    AV_PIX_FMT_GRAY10, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P10,
    AV_PIX_FMT_GRAY12, AV_PIX_FMT_YUV420P12, AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUV444P12
    };
    *out = formats[i];
    return true;
}

bool ff_vive_vss_descriptor(uint64_t job, uint64_t format, uint64_t *ok, uint64_t *hs, uint64_t *vs)
{
    VVCSPS *s = vss(job)->sps;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(format);
    s->pix_fmt = format; *ok = desc != NULL;
    *hs = desc ? desc->log2_chroma_w : 0; *vs = desc ? desc->log2_chroma_h : 0;
    return true;
}

bool ff_vive_vss_sampling(uint64_t job, uint64_t shift, uint64_t hs, uint64_t vs)
{
    VVCSPS *s = vss(job)->sps;
    s->hshift[0] = s->vshift[0] = 0;
    s->hshift[1] = s->hshift[2] = hs; s->vshift[1] = s->vshift[2] = vs;
    s->pixel_shift = shift;
    return true;
}

bool ff_vive_vss_geometry(uint64_t job, uint64_t *poc, uint64_t *ctb, uint64_t *min_cb, uint64_t *max_t, uint64_t *ts, uint64_t *merge, uint64_t *ibc, uint64_t *gpm, uint64_t *delta, uint64_t *level)
{
    const H266RawSPS *r = vss(job)->raw;
    *poc = r->sps_log2_max_pic_order_cnt_lsb_minus4;
    *ctb = r->sps_log2_ctu_size_minus5;
    *min_cb = r->sps_log2_min_luma_coding_block_size_minus2;
    *max_t = r->sps_max_luma_transform_size_64_flag;
    *ts = r->sps_log2_transform_skip_max_size_minus2;
    *merge = r->sps_six_minus_max_num_merge_cand;
    *ibc = r->sps_six_minus_max_num_ibc_merge_cand;
    *gpm = r->sps_gpm_enabled_flag;
    *delta = r->sps_max_num_merge_cand_minus_max_num_gpm_cand;
    *level = r->sps_log2_parallel_merge_level_minus2;
    return true;
}

bool ff_vive_vss_set_geometry(uint64_t job, uint64_t poc, uint64_t log, uint64_t ctb, uint64_t cb_log, uint64_t cb, uint64_t tb, uint64_t ts, uint64_t merge, uint64_t ibc, uint64_t level)
{
    VVCSPS *s = vss(job)->sps;
    s->max_pic_order_cnt_lsb = poc;
    s->ctb_log2_size_y = log; s->ctb_size_y = ctb;
    s->min_cb_log2_size_y = cb_log; s->min_cb_size_y = cb;
    s->max_tb_size_y = tb; s->max_ts_size = ts;
    s->max_num_merge_cand = merge; s->max_num_ibc_merge_cand = ibc;
    s->log2_parallel_merge_level = level;
    return true;
}

bool ff_vive_vss_gpm(uint64_t job, uint64_t count)
{
    VVCSPS *s = vss(job)->sps;
    s->max_num_gpm_merge_cand = count;
    return true;
}

bool ff_vive_vss_intervals(uint64_t job, uint64_t *enabled, uint64_t *count)
{
    const H266RawSPS *r = vss(job)->raw;
    *enabled = r->sps_ladf_enabled_flag;
    *count = r->sps_num_ladf_intervals_minus2;
    return true;
}

bool ff_vive_vss_count(uint64_t job, uint64_t n)
{
    VVCSPS *s = vss(job)->sps;
    s->num_ladf_intervals = n;
    return true;
}

bool ff_vive_vss_delta(uint64_t job, uint64_t i, uint64_t *d)
{
    const H266RawSPS *r = vss(job)->raw;
    *d = r->sps_ladf_delta_threshold_minus1[i];
    return true;
}

bool ff_vive_vss_value(uint64_t job, uint64_t i, uint64_t v)
{
    VVCSPS *s = vss(job)->sps;
    s->ladf_interval_lower_bound[i] = v;
    return true;
}

bool ff_vive_vss_qp(uint64_t job, uint64_t offset, uint64_t error, uint64_t *status)
{
    const H266RawSPS *r = vss(job)->raw;
    VVCSPS *s = vss(job)->sps;
#define VSS_BYTES(a) (const uint8_t *)(a), sizeof(a)
    if (!vive_vvc_sps_qp(VSS_BYTES(r->sps_qp_table_start_minus26), VSS_BYTES(r->sps_num_points_in_qp_table_minus1),
        VSS_BYTES(r->sps_delta_qp_in_val_minus1), VSS_BYTES(r->sps_delta_qp_diff_val),
        (uint8_t *)s->chroma_qp_table, sizeof(s->chroma_qp_table), offset,
        r->sps_same_qp_table_for_chroma_flag, r->sps_joint_cbcr_enabled_flag,
        sizeof(s->chroma_qp_table[0]), error, status))
        *status = error;
#undef VSS_BYTES
    return true;
}

bool ff_vive_vss_stream(uint64_t job, uint64_t *reorder, uint64_t *vui)
{
    const H266RawSPS *r = vss(job)->raw;
    *reorder = r->sps_dpb_params.dpb_max_num_reorder_pics[r->sps_max_sublayers_minus1];
    *vui = r->sps_vui_parameters_present_flag;
    return true;
}

bool ff_vive_vss_set_reorder(uint64_t job, uint64_t v)
{
    AVCodecContext *c = vss(job)->c;
    c->has_b_frames = v;
    return true;
}

bool ff_vive_vss_vui(uint64_t job, uint64_t *present, uint64_t *id, uint64_t *w, uint64_t *h, uint64_t *colour)
{
    const H266RawVUI *v = &vss(job)->raw->vui;
    *present = v->vui_aspect_ratio_info_present_flag;
    *id = v->vui_aspect_ratio_idc;
    *w = v->vui_sar_width;
    *h = v->vui_sar_height;
    *colour = v->vui_colour_description_present_flag;
    return true;
}

bool ff_vive_vss_unknown_sar(uint64_t job, uint64_t id)
{
    AVCodecContext *c = vss(job)->c;
    av_log(c, AV_LOG_WARNING, "Unknown SAR index: %u.\n", (unsigned)id);
    return true;
}

bool ff_vive_vss_set_sar(uint64_t job, uint64_t w, uint64_t h)
{
    AVCodecContext *c = vss(job)->c;
    ff_set_sar(c, (AVRational){w, h});
    return true;
}

bool ff_vive_vss_colours(uint64_t job, uint64_t *p, uint64_t *t, uint64_t *s, uint64_t *full)
{
    const H266RawVUI *v = &vss(job)->raw->vui;
    *p = v->vui_colour_primaries;
    *t = v->vui_transfer_characteristics;
    *s = v->vui_matrix_coeffs;
    *full = v->vui_full_range_flag;
    return true;
}

bool ff_vive_vss_known_colours(uint64_t job, uint64_t p, uint64_t t, uint64_t s, uint64_t *valid_p, uint64_t *valid_t, uint64_t *valid_s)
{
    *valid_p = av_color_primaries_name(p) != NULL;
    *valid_t = av_color_transfer_name(t) != NULL;
    *valid_s = av_color_space_name(s) != NULL;
    return true;
}

bool ff_vive_vss_set_colours(uint64_t job, uint64_t p, uint64_t t, uint64_t s, uint64_t full)
{
    AVCodecContext *c = vss(job)->c;
    c->color_primaries = p; c->color_trc = t; c->colorspace = s;
    c->color_range = full ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    return true;
}

static int decode_sps(VVCParamSets *ps, AVCodecContext *c, const H266RawSPS *raw, int is_clvss)
{
    VVCSequenceDerivation context = { .ps = ps, .c = c, .raw = raw };
    uint64_t status;
    av_assert0(vive_vvc_sps_decode((uintptr_t)&context, raw->sps_seq_parameter_set_id, is_clvss,
                                   (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR(EINVAL),
                                   (uint32_t)AVERROR(ENOMEM), &status));
    return (int32_t)status;
}
