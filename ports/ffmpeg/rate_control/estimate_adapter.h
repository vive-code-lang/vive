/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vrest_frame(uint64_t job, uint64_t kind, uint64_t *index, uint64_t *pass2, uint64_t *tolerance,
                 uint64_t *spent, uint64_t *rate, uint64_t *lo, uint64_t *hi, uint64_t *spatial,
                 uint64_t *motion, uint64_t *adaptive)
{
    MPVMainEncContext *m = rcp_job(job)->m;
    int min, max;
    get_qminmax(&min,&max,m,kind);
    *lo = min; *hi = max;
    *index = m->s.picture_number;
    *pass2 = rcp_codec(job)->flags & AV_CODEC_FLAG_PASS2;
    *tolerance = rcp_codec(job)->bit_rate_tolerance;
    *spent = m->total_bits; *rate = m->bit_rate;
    *spatial = m->mb_var_sum; *motion = m->mc_mb_var_sum;
    *adaptive = m->s.adaptive_quant;
    return true;
}

bool vrest_previous(uint64_t job, uint64_t *kind, uint64_t *variance, uint64_t *scale, uint64_t *size)
{
    MPVMainEncContext *m = rcp_job(job)->m;
    RateControlContext *r = rcp_context(job);
    *kind = m->last_pict_type;
    *variance = *kind == AV_PICTURE_TYPE_I ? r->last_mb_var_sum : r->last_mc_mb_var_sum;
    *scale = av_double2int(r->last_qscale);
    av_assert1(m->frame_bits >= m->stuffing_bits);
    *size = m->frame_bits - m->stuffing_bits;
    return true;
}

bool vrest_predictor(uint64_t job, uint64_t kind, uint64_t *coeff, uint64_t *count, uint64_t *decay)
{
    Predictor *p = &rcp_context(job)->pred[kind];
    *coeff = av_double2int(p->coeff); *count = av_double2int(p->count); *decay = av_double2int(p->decay);
    return true;
}

bool vrest_train(uint64_t job, uint64_t kind, uint64_t coeff, uint64_t count)
{
    Predictor *p = &rcp_context(job)->pred[kind];
    p->coeff = av_int2double(coeff);
    p->count = av_int2double(count);
    return true;
}

bool vrest_timestamp(uint64_t job, uint64_t kind, uint64_t frame, uint64_t *pts)
{
    MPVEncContext *s = &rcp_job(job)->m->s;
    const MPVPicture *p = kind == AV_PICTURE_TYPE_B || s->c.low_delay ? s->c.cur_pic.ptr : s->c.last_pic.ptr;
    *pts = p && p->f->pts != AV_NOPTS_VALUE ? p->f->pts : frame;
    return true;
}

bool vrest_large(uint64_t job)
{
    av_log(rcp_codec(job), AV_LOG_WARNING, "Bits exceed 64bit range\n");
    return true;
}

bool vrest_recorded(uint64_t job, uint64_t i, uint64_t kind, uint64_t *present, uint64_t *target, uint64_t *q)
{
    *present = i < rcp_context(job)->num_entries;
    if (*present) {
        const RateControlEntry *e = rcp_entry(job,i);
        av_assert0(kind == AV_PICTURE_TYPE_I || kind == e->new_pict_type);
        *target = e->expected_bits;
        *q = av_float2int(e->new_qscale);
    } else {
        av_log(rcp_codec(job), AV_LOG_ERROR, "Input is longer than 2-pass log file\n");
        *target = *q = 0;
    }
    return true;
}

bool vrest_live(uint64_t job, uint64_t *n, uint64_t *f, uint64_t *b, uint64_t *smooth)
{
    MPVMainEncContext *m = rcp_job(job)->m;
    *n = m->s.c.mb_num; *f = m->s.f_code; *b = m->s.b_code;
    *smooth = m->intra_only;
    return true;
}

bool vrest_history(uint64_t job, uint64_t *sum, uint64_t *count, uint64_t *decay)
{
    *sum = av_double2int(rcp_context(job)->short_term_qsum);
    *count = av_double2int(rcp_context(job)->short_term_qcount);
    *decay = av_double2int(rcp_codec(job)->qblur);
    return true;
}

bool vrest_replace_history(uint64_t job, uint64_t sum, uint64_t count)
{
    rcp_context(job)->short_term_qsum = av_int2double(sum);
    rcp_context(job)->short_term_qcount = av_int2double(count);
    return true;
}

bool vrest_debug(uint64_t job, uint64_t lo, uint64_t q, uint64_t hi, uint64_t target, uint64_t comp,
                 uint64_t recent, uint64_t fps)
{
    MPVMainEncContext *m = rcp_job(job)->m;
    if (rcp_codec(job)->debug & FF_DEBUG_RC)
        av_log(rcp_codec(job),AV_LOG_DEBUG,
               "%c qp:%d<%2.1f<%d %d want:%"PRId64" total:%"PRId64" comp:%f st_q:%2.2f "
               "size:%d var:%"PRId64"/%"PRId64" br:%"PRId64" fps:%d\n",
               av_get_picture_type_char(m->s.c.pict_type),(int)lo,av_int2float(q),(int)hi,m->s.picture_number,
               (int64_t)target/1000,m->total_bits/1000,av_int2float(comp),av_int2double(recent),m->frame_bits,
               m->mb_var_sum,m->mc_mb_var_sum,m->bit_rate/1000,(int)av_int2double(fps));
    return true;
}

bool vrest_adapt(uint64_t job, uint64_t q)
{
    adaptive_quantization(rcp_context(job),rcp_job(job)->m,av_int2float(q));
    return true;
}

bool vrest_remember(uint64_t job, uint64_t q)
{
    RateControlContext *r = rcp_context(job);
    MPVMainEncContext *m = rcp_job(job)->m;
    r->last_qscale = av_int2float(q);
    r->last_mc_mb_var_sum = m->mc_mb_var_sum;
    r->last_mb_var_sum = m->mb_var_sum;
    return true;
}

float ff_rate_estimate_qscale(MPVMainEncContext *m, int dry_run)
{
    FFRcPlan job = { .m = m };
    uint64_t q;
    return vive_rc_estimate((uintptr_t)&job, m->s.c.pict_type, dry_run, FF_QP2LAMBDA, &q) ? av_int2float(q) : -1;
}
