/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveEvalSamples {
    EvalContext *s;
    AVFrame *in, *out;
} ViveEvalSamples;

bool vae_capture(uint64_t host, uint64_t index, uint64_t channel)
{
    ViveEvalSamples *p = (ViveEvalSamples *)(uintptr_t)host;
    p->s->channel_values[channel] = ((const double *)p->in->extended_data[channel])[index];
    return true;
}
bool vae_evaluate(uint64_t host, uint64_t index, uint64_t channel, uint64_t filter)
{
    ViveEvalSamples *p = (ViveEvalSamples *)(uintptr_t)host;
    ((double *)p->out->extended_data[channel])[index] =
        av_expr_eval(p->s->expr[channel], p->s->var_values, filter ? p->s : NULL);
    return true;
}
bool vae_fill(uint64_t host, uint64_t input, uint64_t output, uint64_t origin, uint64_t count)
{
    AVFilterContext *ctx = vae_context(host);
    EvalContext *s = ctx->priv;
    AVFrame *in = vae_frame(input), *out = vae_frame(output);
    AVFilterLink *link = in ? ctx->inputs[0] : ctx->outputs[0];
    ViveEvalSamples samples = { s, in, out };
    return vive_expression_samples((uint8_t *)s->var_values, sizeof(s->var_values), (uintptr_t)&samples,
                                   origin, count, link->sample_rate, in ? link->ch_layout.nb_channels : 0,
                                   ctx->outputs[0]->ch_layout.nb_channels, in != NULL,
                                   in ? in->pts : AV_NOPTS_VALUE, link->time_base.num,
                                   link->time_base.den, HAVE_BIGENDIAN);
}
bool vae_allocate(uint64_t host, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vae_context(host)->outputs[0], count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vae_copy_props(uint64_t raw, uint64_t input)
{
    av_frame_copy_props(vae_frame(raw), vae_frame(input));
    return true;
}
bool vae_release(uint64_t raw)
{
    AVFrame *frame = vae_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vae_advance(uint64_t host, uint64_t next) { vae_private(host)->n = next; return true; }
bool vae_stamp(uint64_t host, uint64_t raw, uint64_t pts, uint64_t next)
{
    EvalContext *s = vae_private(host);
    AVFrame *frame = vae_frame(raw);
    frame->pts = pts;
    frame->sample_rate = s->sample_rate;
    s->pts = next;
    return true;
}
bool vae_send(uint64_t host, uint64_t raw, uint64_t *code)
{
    *code = ff_filter_frame(vae_context(host)->outputs[0], vae_frame(raw));
    return true;
}
bool vae_eof(uint64_t host, uint64_t pts)
{
    ff_outlink_set_status(vae_context(host)->outputs[0], AVERROR_EOF, pts);
    return true;
}
static int activate(AVFilterContext *ctx)
{
    const EvalContext *s = ctx->priv;
    uint64_t status;
    return vive_expression_source((uintptr_t)ctx, s->n, s->pts, s->duration, s->sample_rate, s->nb_samples,
                                  ff_outlink_frame_wanted(ctx->outputs[0]), FFERROR_NOT_READY, AVERROR(ENOMEM),
                                  AVERROR_BUG, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    const EvalContext *s = link->dst->priv;
    uint64_t status;
    return vive_expression_filter((uintptr_t)link->dst, (uintptr_t)in, s->n, in->nb_samples,
                                  AVERROR(ENOMEM), AVERROR_BUG, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
