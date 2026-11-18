/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_rate_control.h"

typedef struct FFRcPlan {
    MPVMainEncContext *m;
    RateControlEntry seed;
    double *q, *smooth;
} FFRcPlan;

static inline FFRcPlan *rcp_job(uint64_t j) { return (FFRcPlan *)(uintptr_t)j; }
static inline RateControlContext *rcp_context(uint64_t j) { return &rcp_job(j)->m->rc_context; }
static inline AVCodecContext *rcp_codec(uint64_t j) { return rcp_job(j)->m->s.c.avctx; }
static inline RateControlEntry *rcp_entry(uint64_t j, uint64_t i)
{
    return i == UINT64_MAX ? &rcp_job(j)->seed : &rcp_context(j)->entry[i];
}

bool vrp_buffer_profile(uint64_t j, uint64_t *use, uint64_t *size, uint64_t *rate, uint64_t *initial)
{
    const AVCodecContext *a = rcp_codec(j);
    *use = av_float2int(a->rc_max_available_vbv_use);
    *size = a->rc_buffer_size;
    *rate = a->rc_max_rate;
    *initial = a->rc_initial_buffer_occupancy;
    return true;
}

bool vrp_picture_profile(uint64_t j, uint64_t *second, uint64_t *blur, uint64_t *lo, uint64_t *hi,
                         uint64_t *rate, uint64_t *gop, uint64_t *b, uint64_t *mb, uint64_t *kind, uint64_t *complexity)
{
    const MPVMainEncContext *m = rcp_job(j)->m;
    const AVCodecContext *a = rcp_codec(j);
    *second = !!(a->flags & AV_CODEC_FLAG_PASS2);
    *blur = av_float2int(a->qblur);
    *lo = a->qmin; *hi = a->qmax;
    *rate = m->bit_rate; *gop = m->gop_size; *b = m->max_b_frames;
    *mb = m->s.c.mb_num; *kind = m->s.c.pict_type;
    *complexity = av_float2int(m->rc_context.initial_cplx);
    return true;
}

bool vrp_adaptive_profile(uint64_t j, uint64_t *enabled, uint64_t *stride, uint64_t *height)
{
    const MPVEncContext *s = &rcp_job(j)->m->s;
    *enabled = s->adaptive_quant; *stride = s->c.mb_stride; *height = s->c.mb_height;
    return true;
}

bool vrp_fps(uint64_t j, uint64_t *raw) { *raw = av_double2int(get_fps(rcp_codec(j))); return true; }
bool vrp_use(uint64_t j, uint64_t raw) { rcp_codec(j)->rc_max_available_vbv_use = av_int2float(raw); return true; }
bool vrp_buffer(uint64_t j, uint64_t raw) { rcp_context(j)->buffer_index = av_int2double(raw); return true; }

bool vrp_equation(uint64_t j, uint64_t *status)
{
    static const char *const vars[] = {
        "PI", "E", "iTex", "pTex", "tex", "mv", "fCode", "iCount", "mcVar", "var",
        "isI", "isP", "isB", "avgQP", "qComp", "avgIITex", "avgPITex", "avgPPTex",
        "avgBPTex", "avgTex", NULL
    };
    static const char *const names[] = { "bits2qp", "qp2bits", NULL };
    static double (*const fn[])(void *, double) = { bits2qp_cb, qp2bits_cb, NULL };
    RateControlContext *r = rcp_context(j);
    int code = av_expr_parse(&r->rc_eq_eval, r->rc_eq ? r->rc_eq : "tex^qComp", vars,
                             names, fn, NULL, NULL, 0, rcp_codec(j));
    if (code < 0) av_log(rcp_codec(j), AV_LOG_ERROR, "Error parsing rc_eq \"%s\"\n", r->rc_eq);
    *status = code;
    return true;
}

bool vrp_reset_kind(uint64_t j, uint64_t k, uint64_t coeff, uint64_t count, uint64_t decay, uint64_t last)
{
    RateControlContext *r = rcp_context(j);
    r->pred[k] = (Predictor){ .coeff = av_int2double(coeff), .count = count, .decay = av_int2double(decay) };
    r->i_cplx_sum[k] = r->p_cplx_sum[k] = r->mv_bits_sum[k] = r->qscale_sum[k] = r->frame_count[k] = count;
    r->last_qscale_for[k] = av_int2double(last);
    return true;
}

bool vrp_short(uint64_t j, uint64_t raw)
{
    RateControlContext *r = rcp_context(j);
    r->short_term_qsum = r->short_term_qcount = r->pass1_rc_eq_output_sum = r->pass1_wanted_bits = av_int2double(raw);
    return true;
}

bool vrp_entries(uint64_t j, uint64_t count, uint64_t *status)
{
    RateControlContext *r = rcp_context(j);
    r->entry = av_mallocz(count * sizeof(*r->entry));
    if (r->entry) r->num_entries = count;
    *status = r->entry ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vrp_skipped(uint64_t j, uint64_t i, uint64_t kind, uint64_t scale, uint64_t misc, uint64_t variance)
{
    RateControlEntry *e = rcp_entry(j, i);
    e->pict_type = e->new_pict_type = kind;
    e->qscale = e->new_qscale = scale;
    e->misc_bits = misc; e->mb_var_sum = variance;
    return true;
}

bool vrp_check_picture(uint64_t row, uint64_t count)
{
    av_assert0((int)row >= 0);
    av_assert0((int)row < (int)count);
    return true;
}

bool vrp_scan_float(const uint8_t *src, size_t len, uint64_t at, uint64_t *after, uint64_t *raw)
{
    float value = 0;
    int used = 0;
    if (at < len) sscanf((const char *)src + at, "%f%n", &value, &used);
    *after = at + used; *raw = av_float2int(value);
    return true;
}

bool vrp_field(uint64_t j, uint64_t row, uint64_t field, uint64_t raw)
{
    RateControlEntry *e = rcp_entry(j, row);
    switch (field) {
    case 0: e->pict_type = raw; break;
    case 1: e->qscale = av_int2float(raw); break;
    case 2: e->i_tex_bits = raw; break;
    case 3: e->p_tex_bits = raw; break;
    case 4: e->mv_bits = raw; break;
    case 5: e->misc_bits = raw; break;
    case 6: e->f_code = raw; break;
    case 7: e->b_code = raw; break;
    case 8: e->mc_mb_var_sum = raw; break;
    case 9: e->mb_var_sum = raw; break;
    case 10: e->i_count = raw; break;
    case 11: e->header_bits = raw; break;
    }
    return true;
}

bool vrp_read_stats(uint64_t j, uint64_t *count, uint64_t *status)
{
    MPVMainEncContext *m = rcp_job(j)->m;
    char *stats = rcp_codec(j)->stats_in;
    return vive_rc_plan_read_stats((uint8_t *)stats, stats ? strlen(stats) : 0, j, !!stats,
                                   m->max_b_frames, m->s.c.mb_num, FF_QP2LAMBDA,
                                   INT_MAX / sizeof(RateControlEntry), count, status);
}

bool vrp_entry(uint64_t j, uint64_t i, uint64_t *kind, uint64_t *intra, uint64_t *inter,
               uint64_t *motion, uint64_t *misc, uint64_t *scale)
{
    const RateControlEntry *e = rcp_entry(j, i);
    *kind = e->pict_type; *intra = e->i_tex_bits; *inter = e->p_tex_bits;
    *motion = e->mv_bits; *misc = e->misc_bits; *scale = av_float2int(e->qscale);
    return true;
}

bool vrp_set_kind(uint64_t j, uint64_t i, uint64_t k) { rcp_entry(j, i)->new_pict_type = k; return true; }
bool vrp_kind(uint64_t j, uint64_t i, uint64_t *k) { *k = rcp_entry(j, i)->new_pict_type; return true; }

bool vrp_sums(uint64_t j, uint64_t k, uint64_t *intra, uint64_t *inter, uint64_t *mv, uint64_t *frames)
{
    const RateControlContext *r = rcp_context(j);
    *intra = r->i_cplx_sum[k]; *inter = r->p_cplx_sum[k];
    *mv = r->mv_bits_sum[k]; *frames = r->frame_count[k];
    return true;
}

bool vrp_put_sums(uint64_t j, uint64_t k, uint64_t intra, uint64_t inter, uint64_t mv, uint64_t frames)
{
    RateControlContext *r = rcp_context(j);
    r->i_cplx_sum[k] = intra; r->p_cplx_sum[k] = inter;
    r->mv_bits_sum[k] = mv; r->frame_count[k] = frames;
    return true;
}

bool vrp_seed_entry(uint64_t j, uint64_t kind, uint64_t scale, uint64_t variance, uint64_t mb,
                    uint64_t itex, uint64_t ptex, uint64_t mv, uint64_t intra, uint64_t f, uint64_t b)
{
    rcp_job(j)->seed = (RateControlEntry){ .pict_type = kind, .new_pict_type = kind,
        .mc_mb_var_sum = variance, .mb_var_sum = mb, .qscale = scale, .f_code = f, .b_code = b,
        .misc_bits = 1, .i_count = intra, .i_tex_bits = itex, .p_tex_bits = ptex, .mv_bits = mv };
    return true;
}

bool vrp_wanted(uint64_t j, uint64_t *bits, uint64_t *sum)
{
    *bits = av_double2int(rcp_context(j)->pass1_wanted_bits);
    *sum = av_double2int(rcp_context(j)->pass1_rc_eq_output_sum);
    return true;
}
bool vrp_set_wanted(uint64_t j, uint64_t bits) { rcp_context(j)->pass1_wanted_bits = av_int2double(bits); return true; }

bool vrp_available(uint64_t j, uint64_t count, uint64_t *bits)
{
    *bits = av_rescale_q(rcp_job(j)->m->bit_rate, (AVRational){ count, 1 }, get_fpsQ(rcp_codec(j)));
    return true;
}

bool vrp_work(uint64_t j, uint64_t count, uint64_t *status)
{
    FFRcPlan *p = rcp_job(j);
    p->q = av_malloc_array(count, sizeof(double));
    p->smooth = av_malloc_array(count, sizeof(double));
    if (!p->q || !p->smooth) {
        av_free(p->q);
        av_free(p->smooth);
        *status = AVERROR(ENOMEM);
    } else *status = 0;
    return true;
}

bool vrp_free_work(uint64_t j) { av_free(rcp_job(j)->q); av_free(rcp_job(j)->smooth); return true; }

bool vrp_search(uint64_t j, uint64_t count, uint64_t bits, uint64_t filter, uint64_t *expected, uint64_t *over)
{
    FFRcPlan *p = rcp_job(j);
    size_t bytes = sizeof(double) * count;
    return vive_rc_plan_pass2((uint8_t *)p->q, bytes, (uint8_t *)p->smooth, bytes,
                              j, count, bits, filter, av_float2int(rcp_codec(j)->qblur),
                              rcp_codec(j)->rc_buffer_size, HAVE_BIGENDIAN, expected, over);
}

bool vrp_check_filter(uint64_t filter) { av_assert0((int)filter % 2 == 1); return true; }
bool vrp_get_q(uint64_t j, uint64_t i, uint64_t factor, uint64_t frame, uint64_t *q)
{
    *q = av_double2int(get_qscale(rcp_job(j)->m, rcp_entry(j, i), av_int2double(factor), frame));
    return true;
}

bool vrp_recent(uint64_t j, uint64_t kind, uint64_t raw) { rcp_context(j)->last_qscale_for[kind] = av_int2double(raw); return true; }
bool vrp_diff(uint64_t j, uint64_t i, uint64_t raw, uint64_t *q)
{
    *q = av_double2int(get_diff_limited_q(rcp_job(j)->m, rcp_entry(j, i), av_int2double(raw)));
    return true;
}

bool vrp_modify(uint64_t j, uint64_t i, uint64_t raw, uint64_t frame, uint64_t *q)
{
    *q = av_double2int(modify_qscale(rcp_job(j)->m, rcp_entry(j, i), av_int2double(raw), frame));
    return true;
}

bool vrp_predict(uint64_t j, uint64_t i, uint64_t quant, uint64_t *bits, uint64_t *mv, uint64_t *misc)
{
    RateControlEntry *e = rcp_entry(j, i);
    e->new_qscale = av_int2float(quant);
    *bits = av_double2int(qp2bits(e, e->new_qscale));
    *mv = e->mv_bits; *misc = e->misc_bits;
    return true;
}

bool vrp_vbv(uint64_t j, uint64_t bits, uint64_t *stuffing)
{
    *stuffing = ff_vbv_update(rcp_job(j)->m, (int)bits);
    return true;
}

bool vrp_expected(uint64_t j, uint64_t i, uint64_t bits) { rcp_entry(j, i)->expected_bits = bits; return true; }

bool vrp_new_q(uint64_t j, uint64_t i, uint64_t *q)
{
    const RateControlEntry *rce = rcp_entry(j, i);
    ff_dlog(rcp_codec(j), "[lavc rc] entry[%d].new_qscale = %.3f  qp = %.3f\n", (int)i,
            rce->new_qscale, rce->new_qscale / FF_QP2LAMBDA);
    *q = av_float2int(rce->new_qscale);
    return true;
}

bool vrp_trace_step(uint64_t j, uint64_t expected, uint64_t available, uint64_t factor)
{
    ff_dlog(rcp_codec(j), "expected_bits: %f all_available_bits: %d rate_factor: %f\n",
            av_int2double(expected), (int)available, av_int2double(factor));
    return true;
}

bool vrp_diagnostics(uint64_t j, uint64_t rate, uint64_t avg)
{
    AVCodecContext *a = rcp_codec(j);
    av_log(a, AV_LOG_DEBUG, "[lavc rc] requested bitrate: %"PRId64" bps  expected bitrate: %"PRId64" bps\n",
           rcp_job(j)->m->bit_rate, (int64_t)rate);
    av_log(a, AV_LOG_DEBUG, "[lavc rc] estimated target average qp: %.3f\n", av_int2float(avg));
    return true;
}

bool vrp_log(uint64_t j, uint64_t which, uint64_t line, uint64_t n)
{
    AVCodecContext *a = rcp_codec(j);
    switch (which) {
    case 1: av_log(a, AV_LOG_ERROR, "statistics are damaged at line %d, parser out=%d\n", (int)line, (int)n); break;
    case 2: av_log(a, AV_LOG_ERROR, "requested bitrate is too low\n"); break;
    case 3: av_log(a, AV_LOG_INFO, "[lavc rc] Using all of requested bitrate is not necessary for this video with these parameters.\n"); break;
    case 4: av_log(a, AV_LOG_ERROR, "[lavc rc] Error: bitrate too low for this video with these parameters.\n"); break;
    case 5: av_log(a, AV_LOG_ERROR, "[lavc rc] Error: 2pass curve failed to converge\n"); break;
    case 6: av_log(a, AV_LOG_ERROR, "qblur too large\n"); break;
    }
    return true;
}

bool vrp_adaptive(uint64_t j, uint64_t size, uint64_t *status)
{
    RateControlContext *r = rcp_context(j);
    r->cplx_tab = av_malloc_array(size, 2 * sizeof(*r->cplx_tab));
    if (r->cplx_tab) r->bits_tab = r->cplx_tab + size;
    *status = r->cplx_tab ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vrp_release(uint64_t ctx, uint64_t field)
{
    RateControlContext *r = (RateControlContext *)(uintptr_t)ctx;
    switch (field) {
    case 0: av_expr_free(r->rc_eq_eval); r->rc_eq_eval = NULL; break;
    case 1: av_freep(&r->entry); break;
    case 2: av_freep(&r->cplx_tab); break;
    }
    return true;
}

av_cold int ff_rate_control_init(MPVMainEncContext *m)
{
    FFRcPlan p = { .m = m };
    uint64_t rc;
    return vive_rc_plan_open((uintptr_t)&p, FF_QP2LAMBDA, &rc) ? (int)rc : AVERROR_BUG;
}

av_cold void ff_rate_control_uninit(RateControlContext *rcc)
{
    vive_rc_plan_close((uintptr_t)rcc);
}
