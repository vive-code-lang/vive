/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVFilterContext *fqs_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static FIREqualizerContext *fqs_state(uint64_t h) { return fqs_ctx(h)->priv; }

bool vfireq_plane(uint64_t h, uint64_t raw, uint64_t ch, uint64_t kernel, uint64_t mode)
{
    FIREqualizerContext *s = fqs_state(h);
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    const size_t stride = 2 * (size_t)s->rdft_len;
    float *history = s->conv_buf + ch * stride;
    const float *coeff = s->kernel_buf + kernel * stride;
    float *left = (float *)frame->extended_data[ch];
    float *right = mode == FIREQ_STEREO ? (float *)frame->extended_data[ch + 1] : NULL;
    return fireq_convolution(s, coeff, history, s->conv_idx + ch, left, right,
                             frame->nb_samples, (enum FireqConvolutionMode)mode);
}
bool vfireq_scale_time(uint64_t h, uint64_t n, uint64_t *ticks)
{
    const AVFilterLink *in = fqs_ctx(h)->inputs[0];
    *ticks = av_rescale_q(n, (AVRational){ 1, in->sample_rate }, in->time_base);
    return true;
}
bool vfireq_clock(uint64_t h, uint64_t raw, uint64_t pts, uint64_t next, uint64_t largest)
{
    ((AVFrame *)(uintptr_t)raw)->pts = (int64_t)pts;
    fqs_state(h)->next_pts = (int64_t)next;
    fqs_state(h)->frame_nsamples_max = largest;
    return true;
}
bool vfireq_forward(uint64_t h, uint64_t raw, uint64_t *result)
{
    *result = ff_filter_frame(fqs_ctx(h)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    const FIREqualizerContext *s = ctx->priv;
    uint64_t rc;
    if (!vive_fireq_frame((uintptr_t)ctx, (uintptr_t)frame, in->ch_layout.nb_channels,
                          frame->nb_samples, s->fft_ctx != NULL, s->multi, s->min_phase, s->zero_phase,
                          s->fir_len, frame->pts, AV_NOPTS_VALUE, s->frame_nsamples_max, &rc)) {
        av_frame_free(&frame);
        return AVERROR_BUG;
    }
    return (int)rc;
}
bool vfireq_request(uint64_t h, uint64_t *rc, uint64_t *left, uint64_t *largest, uint64_t *clock)
{
    const FIREqualizerContext *s = fqs_state(h);
    *rc = ff_request_frame(fqs_ctx(h)->inputs[0]);
    *left = s->remaining; *largest = s->frame_nsamples_max; *clock = s->next_pts;
    return true;
}
bool vfireq_silence(uint64_t h, uint64_t count, uint64_t pts, uint64_t *raw)
{
    AVFilterLink *out = fqs_ctx(h)->outputs[0];
    AVFrame *frame = ff_get_audio_buffer(out, (int)count);
    if (!frame) return false;
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples, out->ch_layout.nb_channels, frame->format);
    frame->pts = (int64_t)pts;
    *raw = (uintptr_t)frame;
    return true;
}
bool vfireq_remaining(uint64_t h, uint64_t n) { fqs_state(h)->remaining = n; return true; }
bool vfireq_filter(uint64_t h, uint64_t raw, uint64_t *rc)
{
    *rc = filter_frame(fqs_ctx(h)->inputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
static int request_frame(AVFilterLink *out)
{
    uint64_t rc;
    return vive_fireq_request((uintptr_t)out->src, AVERROR_EOF, AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}

bool vfireq_options(uint64_t h, uint64_t *gain, uint64_t *entries)
{
    const FIREqualizerContext *s = fqs_state(h);
    *gain = (uintptr_t)SELECT_GAIN(s); *entries = (uintptr_t)SELECT_GAIN_ENTRY(s);
    return true;
}
bool vfireq_same(uint64_t a, uint64_t b, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)a, (const char *)(uintptr_t)b);
    return true;
}
bool vfireq_skip(uint64_t h, uint64_t k)
{
    av_log(fqs_ctx(h), AV_LOG_DEBUG, "equal %s, do not rebuild.\n", k == 1 ? "gain" : "gain_entry");
    return true;
}
bool vfireq_strdup(uint64_t raw, uint64_t *copy)
{
    *copy = (uintptr_t)av_strdup((const char *)(uintptr_t)raw);
    return *copy != 0;
}
bool vfireq_dispose(uint64_t raw) { av_free((void *)(uintptr_t)raw); return true; }
bool vfireq_update(uint64_t h, uint64_t k, uint64_t text)
{
    FIREqualizerContext *s = fqs_state(h);
    char **slot = k == 1 ? &s->gain_cmd : &s->gain_entry_cmd;
    av_freep(slot); *slot = (char *)(uintptr_t)text;
    return true;
}
bool vfireq_generate(uint64_t h, uint64_t gain, uint64_t entries, uint64_t *rc)
{
    *rc = generate_kernel(fqs_ctx(h), (const char *)(uintptr_t)gain, (const char *)(uintptr_t)entries);
    return true;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    const AVOption *option = av_opt_find(ctx->priv, cmd, NULL, AV_OPT_FLAG_RUNTIME_PARAM, 0);
    unsigned kind = 0;
    uint64_t rc;
    if (option && option->offset == OFFSET(gain)) kind = 1;
    if (option && option->offset == OFFSET(gain_entry)) kind = 2;
    return vive_fireq_command((uintptr_t)ctx, kind, (uintptr_t)args, AVERROR(ENOSYS), AVERROR(ENOMEM), &rc)
           ? (int)rc : AVERROR_BUG;
}
