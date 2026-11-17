/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_output_api.h"

typedef struct {
    AVCodecContext *codec;
    AVFrame *out;
    AV1DecContext *s;
    AVMasteringDisplayMetadata *master;
    AVFilmGrainAOMParams *aom;
    AVBufferRef *captions;
    AV1RawMetadataITUTT35 t35;
} ViveAV1Output;

bool ff_vive_av1o_captions(uint64_t job, uint64_t pos, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = ff_parse_a53_cc(&j->captions, j->t35.payload+pos, j->t35.payload_size-pos);
    return true;
}

bool ff_vive_av1o_attach_captions(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = ff_frame_new_side_data_from_buf(j->codec, j->out, AV_FRAME_DATA_A53_CC, &j->captions);
    return true;
}

bool ff_vive_av1o_caption_mark(uint64_t job)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    j->codec->properties |= FF_CODEC_PROPERTY_CLOSED_CAPTIONS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_av1o_hdrplus(uint64_t job, uint64_t pos, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    AVDynamicHDRPlus *hdr = av_dynamic_hdr_plus_create_side_data(j->out);
    *status = hdr ? av_dynamic_hdr_plus_from_t35(hdr, j->t35.payload+pos, j->t35.payload_size-pos) : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_av1o_dovi(uint64_t job, uint64_t pos, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = ff_dovi_rpu_parse(&j->s->dovi, j->t35.payload+pos, j->t35.payload_size-pos, j->codec->err_recognition);
    return true;
}

bool ff_vive_av1o_dovi_warning(uint64_t job)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    av_log(j->codec, AV_LOG_WARNING, "Error parsing DOVI OBU.\n");
    return true;
}

bool ff_vive_av1o_attach_dovi(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = ff_dovi_attach_side_data(&j->s->dovi, j->out);
    return true;
}

bool ff_vive_av1o_ref(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = av_frame_ref(j->out, j->s->cur_frame.f);
    return true;
}

bool ff_vive_av1o_unref(uint64_t job)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    av_frame_unref(j->out);
    return true;
}

bool ff_vive_av1o_master_new(uint64_t job, uint64_t *status, uint64_t *present)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = ff_decode_mastering_display_new(j->codec, j->out, &j->master);
    *present = !!j->master;
    return true;
}

bool ff_vive_av1o_master_primary(uint64_t job, uint64_t i, uint64_t den)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    const AV1RawMetadataHDRMDCV *md = j->s->mdcv;
    j->master->display_primaries[i][0] = av_make_q(md->primary_chromaticity_x[i], den);
    j->master->display_primaries[i][1] = av_make_q(md->primary_chromaticity_y[i], den);
    return true;
}

bool ff_vive_av1o_master_white(uint64_t job, uint64_t den)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    j->master->white_point[0] = av_make_q(j->s->mdcv->white_point_chromaticity_x, den);
    j->master->white_point[1] = av_make_q(j->s->mdcv->white_point_chromaticity_y, den);
    j->master->has_primaries = 1;
    return true;
}

bool ff_vive_av1o_master_luma(uint64_t job, uint64_t max_den, uint64_t min_den)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    j->master->max_luminance = av_make_q(j->s->mdcv->luminance_max, max_den);
    j->master->min_luminance = av_make_q(j->s->mdcv->luminance_min, min_den);
    j->master->has_luminance = 1;
    return true;
}

bool ff_vive_av1o_light(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    AVContentLightMetadata *light;
    int ret = ff_decode_content_light_new(j->codec, j->out, &light);
    *status = ret;
    if (ret >= 0 && light) {
        light->MaxCLL = j->s->cll->max_cll;
        light->MaxFALL = j->s->cll->max_fall;
    }
    return true;
}

bool ff_vive_av1o_pop(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    *status = av_fifo_read(j->s->itut_t35_fifo, &j->t35, 1);
    return true;
}

bool ff_vive_av1o_t35(uint64_t job, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    j->captions = NULL;
    if (!vive_av1_t35(job, j->t35.itu_t_t35_country_code, j->t35.payload, j->t35.payload_size, status))
        *status = AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_av1o_release(uint64_t job)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    av_buffer_unref(&j->t35.payload_ref);
    return true;
}

bool ff_vive_av1o_grain_fields(uint64_t job, uint64_t *bias, uint64_t *shift)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    const AV1RawFilmGrainParams *film_grain = &j->s->cur_frame.film_grain;
    *bias = film_grain->grain_scaling_minus_8;
    *shift = film_grain->ar_coeff_shift_minus_6;
    return true;
}

bool ff_vive_av1o_grain_new(uint64_t job, uint64_t scaling, uint64_t coeff_shift, uint64_t *status)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    const AV1RawFilmGrainParams *film_grain = &j->s->cur_frame.film_grain;
    AVFrame *frame = j->out;
    AVFilmGrainParams *fgp = av_film_grain_params_create_side_data(frame);
    if (!fgp) { *status = AVERROR(ENOMEM); return true; }
    const AVPixFmtDescriptor *pixdesc = av_pix_fmt_desc_get(frame->format);
    fgp->type = AV_FILM_GRAIN_PARAMS_AV1;
    fgp->seed = film_grain->grain_seed;
    fgp->width = frame->width;
    fgp->height = frame->height;
    fgp->color_range = frame->color_range;
    fgp->color_primaries = frame->color_primaries;
    fgp->color_trc = frame->color_trc;
    fgp->color_space = frame->colorspace;
    fgp->subsampling_x = pixdesc->log2_chroma_w;
    fgp->subsampling_y = pixdesc->log2_chroma_h;

    AVFilmGrainAOMParams *aom = j->aom = &fgp->codec.aom;
    aom->chroma_scaling_from_luma = film_grain->chroma_scaling_from_luma;
    aom->scaling_shift = scaling;
    aom->ar_coeff_lag = film_grain->ar_coeff_lag;
    aom->ar_coeff_shift = coeff_shift;
    aom->grain_scale_shift = film_grain->grain_scale_shift;
    aom->overlap_flag = film_grain->overlap_flag;
    aom->limit_output_range = film_grain->clip_to_restricted_range;
    aom->num_y_points = film_grain->num_y_points;
    aom->num_uv_points[0] = film_grain->num_cb_points;
    aom->num_uv_points[1] = film_grain->num_cr_points;
    aom->uv_mult[0] = film_grain->cb_mult;
    aom->uv_mult[1] = film_grain->cr_mult;
    aom->uv_mult_luma[0] = film_grain->cb_luma_mult;
    aom->uv_mult_luma[1] = film_grain->cr_luma_mult;
    aom->uv_offset[0] = film_grain->cb_offset;
    aom->uv_offset[1] = film_grain->cr_offset;
    *status = 0;
    return true;
}

bool ff_vive_av1o_grain_plane(uint64_t job, uint64_t plane)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    const AV1RawFilmGrainParams *film_grain = &j->s->cur_frame.film_grain;
    AVFilmGrainAOMParams *aom = j->aom;
    const uint8_t *values[] = {film_grain->point_y_value, film_grain->point_cb_value, film_grain->point_cr_value};
    const uint8_t *scale[] = {film_grain->point_y_scaling, film_grain->point_cb_scaling, film_grain->point_cr_scaling};
    const uint8_t *raw[] = {film_grain->ar_coeffs_y_plus_128, film_grain->ar_coeffs_cb_plus_128, film_grain->ar_coeffs_cr_plus_128};
    uint8_t *points[] = {&aom->y_points[0][0], &aom->uv_points[0][0][0], &aom->uv_points[1][0][0]};
    int8_t *coeff[] = {aom->ar_coeffs_y, aom->ar_coeffs_uv[0], aom->ar_coeffs_uv[1]};
    size_t counts[] = {film_grain->num_y_points, film_grain->num_cb_points, film_grain->num_cr_points};
    size_t p = plane == 0 ? sizeof(film_grain->point_y_value) : sizeof(film_grain->point_cb_value);
    size_t n = plane == 0 ? sizeof(aom->ar_coeffs_y) : sizeof(aom->ar_coeffs_uv[0]);
    return vive_av1_grain_plane(values[plane], p, scale[plane], p, raw[plane], n,
                                points[plane], 2*p, (uint8_t *)coeff[plane], n, counts[plane]);
}

bool ff_vive_av1o_times(uint64_t job)
{
    ViveAV1Output *j = (ViveAV1Output *)(uintptr_t)job;
    j->out->pts = j->s->pkt->pts;
    j->out->pkt_dts = j->s->pkt->dts;
    av_packet_unref(j->s->pkt);
    return true;
}

static int set_output_frame(AVCodecContext *c, AVFrame *out)
{
    AV1DecContext *s = c->priv_data;
    ViveAV1Output j = {.codec = c, .s = s, .out = out};
    uint64_t status;
    return vive_av1_output_frame((uintptr_t)&j, s->operating_point_idc, s->cur_frame.spatial_id, !!s->mdcv, !!s->cll,
                                 c->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN,
                                 s->cur_frame.film_grain.apply_grain, &status) ? (int)status : AVERROR_INVALIDDATA;
}
