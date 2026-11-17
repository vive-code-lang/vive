/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct DcChannelJob {
    AudioDeclickContext *s;
    DeclickChannel *c;
    AVFrame *out;
    int ch;
} DcChannelJob;

static inline DcChannelJob *dc_job(uint64_t job) { return (DcChannelJob *)(uintptr_t)job; }

bool vdeclick_predict(uint64_t job, uint64_t *sigma, uint64_t *valid)
{
    DcChannelJob *j = dc_job(job);
    int o = j->s->ar_order, n = j->s->window_size;
    return vive_dc_predict(DC_PLANE(j->s->in,j->ch,n), DC_W(j->c->acoefficients,o+1),
                           DC_W(j->c->acorrelation,o+1), DC_W(j->c->tmp,o),
                           o, n, HAVE_BIGENDIAN, sigma, valid);
}

bool vdeclick_copy(uint64_t job)
{
    DcChannelJob *j = dc_job(job);
    memcpy(j->s->out->extended_data[j->ch], j->s->in->extended_data[j->ch],
           j->s->window_size * sizeof(double));
    return true;
}

bool vdeclick_clicks(uint64_t job, uint64_t sigma, uint64_t *count)
{
    DcChannelJob *j = dc_job(job);
    int o = j->s->ar_order, n = j->s->window_size;
    return vive_dc_clicks(DC_PLANE(j->s->in,j->ch,n), DC_R(j->c->acoefficients,o+1),
                          DC_PLANE(j->s->out,j->ch,n), DC_W(j->c->click,n), DC_W(j->c->index,n),
                          o, n, sigma, dc_bits(j->s->threshold), j->s->nb_burst_samples, HAVE_BIGENDIAN, count);
}

bool vdeclick_clips(uint64_t job, uint64_t *count)
{
    DcChannelJob *j = dc_job(job);
    int n = j->s->window_size, bins = j->s->nb_hbins;
    av_fast_malloc(&j->c->histogram, &j->c->histogram_size, (size_t)bins * sizeof(*j->c->histogram));
    if (!j->c->histogram) {
        *count = (uint64_t)(int64_t)AVERROR(ENOMEM);
        return true;
    }
    return vive_dc_clips(DC_PLANE(j->s->in,j->ch,n), DC_PLANE(j->s->out,j->ch,n),
                         DC_W(j->c->click,n), DC_W(j->c->index,n), DC_W(j->c->histogram,bins),
                         j->s->ar_order, n, bins, dc_bits(j->s->threshold), HAVE_BIGENDIAN, count);
}

bool vdeclick_reserve(uint64_t job, uint64_t which, uint64_t n)
{
    DeclickChannel *c = dc_job(job)->c;
    double **storage[] = { &c->matrix, &c->vector, &c->y };
    int *capacity[] = { &c->matrix_size, &c->vector_size, &c->y_size };
    size_t elements = which ? n : n * n;
    av_fast_malloc(storage[which], capacity[which], elements * sizeof(double));
    return *storage[which] != NULL;
}

bool vdeclick_factor(uint64_t job, uint64_t errors, uint64_t *status)
{
    DcChannelJob *j = dc_job(job);
    int o = j->s->ar_order, n = j->s->window_size;
    return vive_dc_factor(DC_PLANE(j->s->in,j->ch,n), DC_R(j->c->acoefficients,o+1),
                          DC_R(j->c->index,errors), DC_W(j->c->auxiliary,o+1),
                          DC_W(j->c->matrix,errors*errors), DC_W(j->c->vector,errors),
                          o, errors, HAVE_BIGENDIAN, status);
}

bool vdeclick_substitute(uint64_t job, uint64_t n)
{
    DeclickChannel *c = dc_job(job)->c;
    return vive_dc_substitute(DC_R(c->matrix,n*n), DC_R(c->vector,n), DC_W(c->y,n),
                              DC_W(c->interpolated,n), n);
}

bool vdeclick_mark_pending(uint64_t job, uint64_t n)
{
    dc_job(job)->c->pending = n;
    return true;
}

bool vdeclick_apply(uint64_t job, uint64_t errors)
{
    DcChannelJob *j = dc_job(job);
    int n = j->s->window_size;
    return vive_dc_apply(DC_R(j->c->index,errors), DC_R(j->c->interpolated,errors),
                         DC_PLANE(j->s->enabled,0,n), DC_PLANE(j->s->out,j->ch,n),
                         DC_PLANE(j->s->is,j->ch,n), errors, HAVE_BIGENDIAN);
}

bool vdeclick_overlap(uint64_t job)
{
    DcChannelJob *j = dc_job(job);
    int n = j->s->window_size, hop = j->s->hop_size;
    return vive_dc_overlap(DC_PLANE(j->s->out,j->ch,n), DC_R(j->s->window_func_lut,n),
                           DC_PLANE(j->s->buffer,j->ch,2*n), DC_PLANE(j->s->is,j->ch,n),
                           DC_PLANE(j->out,j->ch,hop), n, hop, j->s->overlap_skip,
                           j->s->method, HAVE_BIGENDIAN);
}

typedef struct DcSlice { AVFrame *out; int finish; } DcSlice;
static int filter_channel(AVFilterContext *ctx, void *arg, int ch, int jobs)
{
    DcSlice *slice = arg;
    AudioDeclickContext *s = ctx->priv;
    DcChannelJob job = { s, &s->chan[ch], slice->out, ch };
    uint64_t code;
    if (slice->finish)
        return vive_dc_finish((uintptr_t)&job, job.c->pending) ? 0 : AVERROR_BUG;
    return vive_dc_prepare((uintptr_t)&job, s->is_declip, AVERROR(ENOMEM), &code) ? (int64_t)code : AVERROR_BUG;
}
