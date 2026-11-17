/* SPDX-License-Identifier: LGPL-2.1-or-later */
static SnowContext *vsd_context(uint64_t h) { return (SnowContext *)(uintptr_t)h; }

bool vsdh_code(uint64_t h, uint64_t kind, uint64_t arg, uint64_t *v)
{
    SnowContext *s = vsd_context(h);
    *v = (uint32_t)snow_read(&s->c, s->header_state, kind, arg);
    return true;
}
bool vsdh_first(uint64_t h, uint64_t probability, uint64_t *v)
{
    uint8_t initial = probability;
    *v = snow_read(&vsd_context(h)->c, &initial, 0, 0);
    return true;
}
bool vsdh_traits(uint64_t h, uint64_t *reset, uint64_t *planes, uint64_t *levels, uint64_t *hs,
                 uint64_t *vs, uint64_t *width, uint64_t *height, uint64_t *kind, uint64_t *qlog,
                 uint64_t *mv, uint64_t *bias, uint64_t *depth)
{
    SnowContext *s = vsd_context(h);
    *reset = s->always_reset; *planes = s->nb_planes; *levels = s->spatial_decomposition_count;
    *hs = s->chroma_h_shift; *vs = s->chroma_v_shift; *width = s->avctx->width; *height = s->avctx->height;
    *kind = (uint32_t)s->spatial_decomposition_type; *qlog = (uint32_t)s->qlog;
    *mv = (uint32_t)s->mv_scale; *bias = (uint32_t)s->qbias; *depth = (uint32_t)s->block_max_depth;
    return true;
}
bool vsdh_key(uint64_t h, uint64_t v) { vsd_context(h)->keyframe = v; return true; }
bool vsdh_reset(uint64_t h) { ff_snow_reset_contexts(vsd_context(h)); return true; }
bool vsdh_inter(uint64_t h, uint64_t kind, uint64_t qlog, uint64_t mv, uint64_t bias, uint64_t depth)
{
    SnowContext *s = vsd_context(h);
    s->spatial_decomposition_type = kind; s->qlog = qlog;
    s->mv_scale = mv; s->qbias = bias; s->block_max_depth = depth;
    return true;
}
bool vsdh_stream(uint64_t h, uint64_t version, uint64_t always, uint64_t temporal, uint64_t count)
{
    SnowContext *s = vsd_context(h);
    s->version = version; s->always_reset = always;
    s->temporal_decomposition_type = temporal; s->temporal_decomposition_count = count;
    return true;
}
bool vsdh_levels(uint64_t h, uint64_t n) { vsd_context(h)->spatial_decomposition_count = n; return true; }
bool vsdh_color(uint64_t h, uint64_t n) { vsd_context(h)->colorspace_type = n; return true; }
bool vsdh_sampling(uint64_t h, uint64_t hs, uint64_t vs, uint64_t format, uint64_t planes)
{
    static const enum AVPixelFormat fmts[] = {AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P,
                                              AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV410P};
    SnowContext *s = vsd_context(h);
    s->chroma_h_shift = hs; s->chroma_v_shift = vs; s->avctx->pix_fmt = fmts[format]; s->nb_planes = planes;
    return true;
}
bool vsdh_scalable(uint64_t h, uint64_t v) { vsd_context(h)->spatial_scalability = v; return true; }
bool vsdh_refs(uint64_t h, uint64_t v) { vsd_context(h)->max_ref_frames = v; return true; }
bool vsdh_band_q(uint64_t h, uint64_t p, uint64_t l, uint64_t o, uint64_t *v)
{
    *v = (uint32_t)vsd_context(h)->plane[p].band[l][o].qlog;
    return true;
}
bool vsdh_set_q(uint64_t h, uint64_t p, uint64_t l, uint64_t o, uint64_t v)
{
    vsd_context(h)->plane[p].band[l][o].qlog = (int32_t)v;
    return true;
}
bool vsdh_diagonal(uint64_t h, uint64_t p, uint64_t v) { vsd_context(h)->plane[p].diag_mc = v; return true; }
bool vsdh_taps(uint64_t h, uint64_t p, uint64_t v) { vsd_context(h)->plane[p].htaps = v; return true; }
bool vsdh_coeff(uint64_t h, uint64_t p, uint64_t slot, uint64_t v)
{
    vsd_context(h)->plane[p].hcoeff[slot] = (int8_t)v;
    return true;
}
bool vsdh_copy(uint64_t h)
{
    Plane *p = vsd_context(h)->plane;
    p[2].htaps = p[1].htaps; p[2].diag_mc = p[1].diag_mc;
    memcpy(p[2].hcoeff, p[1].hcoeff, sizeof(p[2].hcoeff));
    return true;
}
bool vsdh_log(uint64_t h, uint64_t why, uint64_t v, uint64_t a)
{
    AVCodecContext *c = vsd_context(h)->avctx;
    switch (why) {
    case 0: av_log(c, AV_LOG_ERROR, "Error s->version is %d\n", (int)v); break;
    case 1: av_log(c, AV_LOG_ERROR, "Error s->spatial_decomposition_count is %d\n", (int)v); break;
    case 2: av_log(c, AV_LOG_ERROR, "unsupported color subsample mode %d %d\n", (int)v, (int)a); break;
    case 3: av_log(c, AV_LOG_ERROR, "unsupported color space\n"); break;
    case 4: av_log(c, AV_LOG_ERROR, "Error s->max_ref_frames is %d\n", (int)v); break;
    case 5: av_log(c, AV_LOG_ERROR, "spatial_decomposition_type %d not supported\n", (int)v); break;
    case 6: av_log(c, AV_LOG_ERROR, "spatial_decomposition_count %d too large for size\n", (int)v); break;
    case 7: av_log(c, AV_LOG_ERROR, "Width %d is too large\n", (int)v); break;
    case 8: av_log(c, AV_LOG_ERROR, "block_max_depth= %d is too large\n", (int)v); break;
    case 9: av_log(c, AV_LOG_ERROR, "qbias %d is too large\n", (int)v); break;
    }
    return true;
}
static int decode_header(SnowContext *s)
{
    uint64_t result;
    return vive_snow_decode_header((uintptr_t)s, (uint32_t)AVERROR_INVALIDDATA, &result)
        ? (int32_t)result : AVERROR_BUG;
}
