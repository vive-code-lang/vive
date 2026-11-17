/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "lifecycle_api.h"
#include "libavutil/intfloat.h"

static void decorrelate(SnowContext *, SubBand *, IDWTELEM *, int, int, int);

static AVCodecContext *snow_life_context(uint64_t ctx)
{
    return (AVCodecContext *)(uintptr_t)ctx;
}

static SnowEncContext *snow_life_encoder(uint64_t ctx)
{
    return snow_life_context(ctx)->priv_data;
}

static AVFrame *snow_life_frame(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vsel_resize(uint64_t frame, uint64_t w, uint64_t h)
{
    AVFrame *f = snow_life_frame(frame);
    f->width = w;
    f->height = h;
    return true;
}

bool vsel_alloc_buffer(uint64_t ctx, uint64_t frame, uint64_t *status)
{
    *status = (int64_t)ff_encode_alloc_frame(snow_life_context(ctx), snow_life_frame(frame));
    return true;
}

bool vsel_frame_plane(uint64_t frame, uint64_t i, uint64_t *present, uint64_t *stride)
{
    AVFrame *f = snow_life_frame(frame);
    *present = f->data[i] != NULL;
    *stride = (int64_t)f->linesize[i];
    return true;
}

bool vsel_move_origin(uint64_t frame, uint64_t i, uint64_t offset)
{
    snow_life_frame(frame)->data[i] += (ptrdiff_t)offset;
    return true;
}

static int get_encode_buffer(SnowContext *s, AVFrame *frame)
{
    uint64_t status;
    return vive_snow_enc_buffer((uintptr_t)s->avctx, (uintptr_t)frame, s->avctx->width,
                                s->avctx->height, s->chroma_h_shift, s->chroma_v_shift,
                                EDGE_WIDTH, &status) ? (int32_t)status : AVERROR_BUG;
}

bool vsel_incompatible(uint64_t ctx)
{
    av_log(snow_life_context(ctx), AV_LOG_ERROR, "The 9/7 wavelet is incompatible with lossless mode.\n");
    return true;
}

bool vsel_set_codec(uint64_t ctx, uint64_t transform, uint64_t scale, uint64_t depth)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    s->spatial_decomposition_type = transform;
    s->mv_scale = scale;
    s->block_max_depth = depth;
    return true;
}

bool vsel_filter(uint64_t ctx, uint64_t plane, uint64_t diag, uint64_t taps, uint64_t c0,
                 uint64_t c1, uint64_t c2, uint64_t fast)
{
    Plane *p = &snow_life_encoder(ctx)->com.plane[plane];
    p->diag_mc = diag;
    p->htaps = taps;
    p->hcoeff[0] = c0;
    p->hcoeff[1] = c1;
    p->hcoeff[2] = c2;
    p->fast_mc = fast;
    return true;
}

bool vsel_halfpel(uint64_t ctx)
{
    ff_hpeldsp_init(&snow_life_encoder(ctx)->com.hdsp, snow_life_context(ctx)->flags);
    return true;
}

bool vsel_common_init(uint64_t ctx, uint64_t *status)
{
    *status = (int64_t)ff_snow_common_init(snow_life_context(ctx));
    return true;
}

bool vsel_qpel(uint64_t ctx, uint64_t size, uint64_t slot)
{
    SnowEncContext *e = snow_life_encoder(ctx);
    e->qdsp.put_qpel_pixels_tab[size][slot] = e->qdsp.put_no_rnd_qpel_pixels_tab[size][slot] =
        e->com.h264qpel.put_h264_qpel_pixels_tab[size][slot];
    return true;
}

bool vsel_start_me(uint64_t ctx, uint64_t *status)
{
    SnowEncContext *e = snow_life_encoder(ctx);
    AVCodecContext *avctx = snow_life_context(ctx);
    ff_me_cmp_init(&e->mecc, avctx);
    *status = (int64_t)ff_me_init(&e->m.s.me, avctx, &e->mecc, 0);
    return true;
}

bool vsel_mpeg_dsp(uint64_t ctx)
{
    ff_mpegvideoencdsp_init(&snow_life_encoder(ctx)->mpvencdsp, snow_life_context(ctx));
    return true;
}

bool vsel_blocks(uint64_t ctx, uint64_t *w, uint64_t *h)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    ff_snow_alloc_blocks(s);
    *w = s->b_width;
    *h = s->b_height;
    return true;
}

bool vsel_rate_fields(uint64_t ctx, uint64_t mb_count)
{
    SnowEncContext *e = snow_life_encoder(ctx);
    AVCodecContext *avctx = snow_life_context(ctx);
    e->com.version = 0;
    e->m.s.c.avctx = avctx;
    e->m.bit_rate = avctx->bit_rate;
    e->m.lmin = avctx->mb_lmin;
    e->m.lmax = avctx->mb_lmax;
    e->m.s.c.mb_num = mb_count;
    return true;
}

bool vsel_scratch(uint64_t ctx, uint64_t rows, uint64_t row_bytes, uint64_t *ok)
{
    MotionEstContext *me = &snow_life_encoder(ctx)->m.s.me;
    me->temp = me->scratchpad = av_calloc(rows, row_bytes);
    *ok = me->scratchpad != NULL;
    return true;
}

bool vsel_mv_penalty(uint64_t ctx)
{
    snow_life_encoder(ctx)->m.s.me.mv_penalty = ff_h263_get_mv_penalty();
    return true;
}

bool vsel_refs(uint64_t ctx, uint64_t refs)
{
    snow_life_encoder(ctx)->com.max_ref_frames = refs;
    return true;
}

bool vsel_stats(uint64_t ctx, uint64_t size, uint64_t *ok)
{
    AVCodecContext *avctx = snow_life_context(ctx);
    avctx->stats_out = av_mallocz(size);
    *ok = avctx->stats_out != NULL;
    return true;
}

bool vsel_rate_init(uint64_t ctx, uint64_t *status)
{
    *status = (int64_t)ff_rate_control_init(&snow_life_encoder(ctx)->m);
    return true;
}

bool vsel_pass1(uint64_t ctx, uint64_t enabled)
{
    snow_life_encoder(ctx)->pass1_rc = enabled;
    return true;
}

bool vsel_channels(uint64_t ctx, uint64_t count, uint64_t gray)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    s->nb_planes = count;
    s->colorspace_type = gray;
    return true;
}

bool vsel_subsampling(uint64_t ctx, uint64_t *status)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    *status = (int64_t)av_pix_fmt_get_chroma_sub_sample(snow_life_context(ctx)->pix_fmt,
                                                        &s->chroma_h_shift, &s->chroma_v_shift);
    return true;
}

bool vsel_new_input(uint64_t ctx, uint64_t *ok)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    s->input_picture = av_frame_alloc();
    *ok = s->input_picture != NULL;
    return true;
}

bool vsel_input_buffer(uint64_t ctx, uint64_t *status)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    *status = (int64_t)get_encode_buffer(s, s->input_picture);
    return true;
}

bool vsel_edge_buffer(uint64_t ctx, uint64_t rows, uint64_t row_bytes, uint64_t *ok)
{
    SnowEncContext *e = snow_life_encoder(ctx);
    e->emu_edge_buffer = av_calloc(rows, row_bytes);
    *ok = e->emu_edge_buffer != NULL;
    return true;
}

bool vsel_ref_arrays(uint64_t ctx, uint64_t ref, uint64_t blocks, uint64_t *ok)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    s->ref_mvs[ref] = av_calloc(blocks, sizeof(*s->ref_mvs[ref]));
    s->ref_scores[ref] = av_calloc(blocks, sizeof(*s->ref_scores[ref]));
    *ok = s->ref_mvs[ref] && s->ref_scores[ref];
    return true;
}

static av_cold int encode_init(AVCodecContext *avctx)
{
    SnowEncContext *e = avctx->priv_data;
    const int flags = avctx->flags;
    const enum AVPixelFormat format = avctx->pix_fmt;
    uint64_t status;
    return vive_snow_enc_init((uintptr_t)avctx, avctx->width, avctx->height, e->pred, avctx->global_quality,
        !!(flags & AV_CODEC_FLAG_QSCALE), !!(flags & AV_CODEC_FLAG_QPEL), !!(flags & AV_CODEC_FLAG_4MV),
        !!(flags & AV_CODEC_FLAG_PASS1), !!(flags & AV_CODEC_FLAG_PASS2), !!avctx->stats_out,
        (int64_t)avctx->refs, format == AV_PIX_FMT_GRAY8, format == AV_PIX_FMT_YUV444P ||
        format == AV_PIX_FMT_YUV420P || format == AV_PIX_FMT_YUV410P, e->motion_est == FF_ME_ITER,
        (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR(EINVAL), &status) ? (int32_t)status : AVERROR_BUG;
}

bool vsel_common_end(uint64_t ctx)
{
    ff_snow_common_end(&snow_life_encoder(ctx)->com);
    return true;
}

bool vsel_rate_end(uint64_t ctx)
{
    ff_rate_control_uninit(&snow_life_encoder(ctx)->m.rc_context);
    return true;
}

bool vsel_drop_input(uint64_t ctx)
{
    av_frame_free(&snow_life_encoder(ctx)->com.input_picture);
    return true;
}

bool vsel_drop_ref(uint64_t ctx, uint64_t ref)
{
    SnowContext *s = &snow_life_encoder(ctx)->com;
    av_freep(&s->ref_mvs[ref]);
    av_freep(&s->ref_scores[ref]);
    return true;
}

bool vsel_drop_scratch(uint64_t ctx)
{
    MotionEstContext *me = &snow_life_encoder(ctx)->m.s.me;
    me->temp = NULL;
    av_freep(&me->scratchpad);
    return true;
}

bool vsel_drop_edges(uint64_t ctx)
{
    av_freep(&snow_life_encoder(ctx)->emu_edge_buffer);
    return true;
}

bool vsel_drop_stats(uint64_t ctx)
{
    av_freep(&snow_life_context(ctx)->stats_out);
    return true;
}

static av_cold int encode_end(AVCodecContext *avctx)
{
    return vive_snow_enc_close((uintptr_t)avctx) ? 0 : AVERROR_BUG;
}

bool vser_log2(uint64_t raw, uint64_t *value)
{
    *value = av_double2int(log2(av_int2double(raw)));
    return true;
}

bool vser_lrint(uint64_t raw, uint64_t *value)
{
    *value = (int64_t)lrint(av_int2double(raw));
    return true;
}

static int qscale2qlog(int qscale)
{
    uint64_t qlog;
    vive_snow_enc_qlog(qscale, &qlog);
    return (int32_t)qlog;
}

static SubBand *snow_rate_band(uint64_t band)
{
    return (SubBand *)(uintptr_t)band;
}

bool vser_band(uint64_t ctx, uint64_t level, uint64_t orientation, uint64_t *handle, uint64_t *qlog)
{
    SubBand *b = &snow_life_encoder(ctx)->com.plane[0].band[level][orientation];
    *handle = (uintptr_t)b;
    *qlog = (int64_t)b->qlog;
    return true;
}

static size_t snow_rate_span(SubBand *b)
{
    return b->height ? (size_t)(b->height-1)*b->stride + b->width : 0;
}

bool vser_copy(uint64_t band)
{
    SubBand *b = snow_rate_band(band);
    size_t n = snow_rate_span(b);
    return vive_snow_enc_copy_band((const uint8_t *)b->buf, n*sizeof(*b->buf),
        (uint8_t *)b->ibuf, n*sizeof(*b->ibuf), b->width, b->height, b->stride, HAVE_BIGENDIAN);
}

bool vser_decorrelate(uint64_t ctx, uint64_t band)
{
    SubBand *b = snow_rate_band(band);
    decorrelate(&snow_life_encoder(ctx)->com, b, b->ibuf, b->stride, 1, 0);
    return true;
}

bool vser_sum(uint64_t band, uint64_t divisor, uint64_t *sum)
{
    SubBand *b = snow_rate_band(band);
    return vive_snow_enc_band_sum((const uint8_t *)b->ibuf, snow_rate_span(b)*sizeof(*b->ibuf),
                                  b->width, b->height, b->stride, divisor, HAVE_BIGENDIAN, sum);
}

bool vser_finish_coefficients(uint64_t sum)
{
    emms_c();
    av_assert0(sum < INT_MAX);
    return true;
}

bool vser_variance(uint64_t ctx, uint64_t intra, uint64_t inter)
{
    MPVMainEncContext *m = &snow_life_encoder(ctx)->m;
    m->mb_var_sum = intra;
    m->mc_mb_var_sum = inter;
    return true;
}

bool vser_estimate(uint64_t ctx, uint64_t frame, uint64_t *quality)
{
    AVFrame *f = snow_life_frame(frame);
    f->quality = ff_rate_estimate_qscale(&snow_life_encoder(ctx)->m, 1);
    *quality = (int64_t)f->quality;
    return true;
}

bool vser_update_q(uint64_t ctx, uint64_t lambda, uint64_t qlog)
{
    SnowEncContext *enc = snow_life_encoder(ctx);
    enc->lambda = lambda;
    enc->com.qlog = qlog;
    return true;
}

static int ratecontrol_1pass(SnowEncContext *enc, AVFrame *pict)
{
    SnowContext *s = &enc->com;
    uint64_t delta;
    return vive_snow_enc_ratecontrol(ff_qexp, sizeof(ff_qexp), (uintptr_t)s->avctx, (uintptr_t)pict,
        s->spatial_decomposition_count, (uint32_t)s->qlog, pict->pict_type == AV_PICTURE_TYPE_I,
        &delta) ? (int32_t)delta : INT_MIN;
}
