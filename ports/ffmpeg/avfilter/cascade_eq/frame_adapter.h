/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CascadeJob {
    AVFrame *in, *out;
} CascadeJob;

static AVFilterContext *cascade_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *cascade_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

static int config_input(AVFilterLink *link)
{
    CascadeContext *s = link->dst->priv;
    s->w = ff_get_audio_buffer(link, 2 * EQ_CAPACITY);
    return s->w ? get_coeffs(link->dst) : AVERROR(ENOMEM);
}

bool EQ_HOST(plane)(uint64_t ctx, uint64_t work, uint64_t channel)
{
    CascadeContext *s = cascade_ctx(ctx)->priv;
    CascadeJob *job = (CascadeJob *)(uintptr_t)work;
    size_t width = av_get_bytes_per_sample(job->out->format);
    size_t bytes = width * job->out->nb_samples;
    const uint8_t *src = job->in == job->out ? NULL : job->in->extended_data[channel];
    ViveCascadeRow *render = width == 4 ? EQ_WORKER(row_f32) : EQ_WORKER(row_f64);
    return render(src, src ? bytes : 0, job->out->extended_data[channel], bytes,
                  (const uint8_t *)s->coeffs, sizeof(s->coeffs), s->w->extended_data[channel],
                  2 * EQ_CAPACITY * width, cascade_stages(s), av_double2int(s->level), HAVE_BIGENDIAN);
}

static int cascade_slice(AVFilterContext *ctx, void *job, int slice, int count)
{
    return EQ_WORKER(slice)((uintptr_t)ctx, (uintptr_t)job, ctx->inputs[0]->ch_layout.nb_channels,
                            slice, count) ? 0 : AVERROR_BUG;
}

bool EQ_HOST(execute)(uint64_t ctx, uint64_t input, uint64_t output, uint64_t jobs)
{
    CascadeJob job = { cascade_frame(input), cascade_frame(output) };
    return ff_filter_execute(cascade_ctx(ctx), cascade_slice, &job, NULL, jobs) >= 0;
}

bool EQ_HOST(allocate)(uint64_t ctx, uint64_t input, uint64_t *raw)
{
    AVFrame *in = cascade_frame(input), *out = ff_get_audio_buffer(cascade_ctx(ctx)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool EQ_HOST(release)(uint64_t raw)
{
    AVFrame *frame = cascade_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool EQ_HOST(send)(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(cascade_ctx(ctx)->outputs[0], cascade_frame(raw));
    return true;
}

bool EQ_HOST(apply)(uint64_t ctx, uint64_t cmd, uint64_t args, uint64_t res, uint64_t len,
                    uint64_t flags, uint64_t *status)
{
    *status = ff_filter_process_command(cascade_ctx(ctx), (const char *)(uintptr_t)cmd, (const char *)(uintptr_t)args,
                                        (char *)(uintptr_t)res, len, flags);
    return true;
}

bool EQ_HOST(reconfigure)(uint64_t ctx, uint64_t *status)
{
    *status = get_coeffs(cascade_ctx(ctx));
    return true;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    uint64_t status;
    if (!EQ_WORKER(command)((uintptr_t)ctx, (uintptr_t)cmd, (uintptr_t)args, (uintptr_t)res,
                            res_len, flags, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    AVFilterContext *ctx = link->dst;
    uint64_t status;
    if (!EQ_WORKER(frame)((uintptr_t)ctx, (uintptr_t)in, av_frame_is_writable(in), cascade_bypass(ctx->priv),
                          link->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
