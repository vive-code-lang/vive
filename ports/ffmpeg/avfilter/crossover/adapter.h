/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "numeric_adapter.h"
#include "libavutil/intfloat.h"

static AVFilterContext *ff_vive_crossover_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioCrossoverContext *ff_vive_crossover_priv(uint64_t raw) { return ff_vive_crossover_ctx(raw)->priv; }
static AVFrame *ff_vive_crossover_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool ff_vive_crossover_number(const uint8_t *token, size_t length, uint64_t *present, uint64_t *raw, uint64_t *suffix)
{
    float f = 0;
    char unit[3] = {0};
    *present = av_sscanf((const char *)token, "%f%2s", &f, unit) >= 1;
    *raw = av_float2int(f);
    *suffix = (uint8_t)unit[0] | (uint16_t)(uint8_t)unit[1] << 8;
    return true;
}
bool ff_vive_crossover_option_error(uint64_t raw, uint64_t type, uint64_t n, uint64_t value)
{
    AVFilterContext *ctx = ff_vive_crossover_ctx(raw);
    if (type == 0 || type == 3)
        av_log(ctx, AV_LOG_ERROR, "Invalid syntax for %s[%d].\n", type ? "gain" : "frequency", (int)n);
    else
        av_log(ctx, AV_LOG_ERROR, "Frequency %f must be %s.\n", av_int2float(value),
               type == 1 ? "positive number" : "in increasing order");
    return true;
}
bool ff_vive_crossover_set_splits(uint64_t raw, uint64_t count) { ff_vive_crossover_priv(raw)->nb_splits = count; return true; }
bool ff_vive_crossover_append_output(uint64_t raw, uint64_t index, uint64_t *status)
{
    AVFilterPad pad = { .type = AVMEDIA_TYPE_AUDIO, .name = av_asprintf("out%d", (int)index) };
    *status = pad.name ? ff_append_outpad_free_name(ff_vive_crossover_ctx(raw), &pad) : AVERROR(ENOMEM);
    return true;
}
typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} VCrossFormats;
bool ff_vive_crossover_formats(uint64_t raw, uint64_t selected, uint64_t *status)
{
    static const enum AVSampleFormat options[][3] = {
        {AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE},
        {AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE},
        {AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE},
    };
    VCrossFormats *f = (VCrossFormats *)(uintptr_t)raw;
    *status = ff_set_sample_formats_from_list2(f->ctx,f->in,f->out,options[selected]);
    return true;
}
bool ff_vive_crossover_storage(uint64_t splits, uint64_t order, uint64_t width, uint64_t *coeff, uint64_t *history)
{
    return vive_cx_storage(splits, order, width, coeff, history);
}
bool ff_vive_crossover_allocate(uint64_t raw, uint64_t coeff, uint64_t history, uint64_t channels)
{
    AudioCrossoverContext *s = ff_vive_crossover_priv(raw);
    s->coeff_bytes = coeff;
    s->stride = history;
    s->coeff = coeff ? av_calloc(1, coeff) : NULL;
    s->history = history ? av_calloc(channels, history) : NULL;
    return (!coeff || s->coeff) && (!history || s->history);
}
bool ff_vive_crossover_prepare(uint64_t raw, uint64_t rate, uint64_t order, uint64_t big)
{
    AudioCrossoverContext *s = ff_vive_crossover_priv(raw);
    return vive_cx_coefficients(s->split_bits, s->nb_splits * 4, s->coeff, s->coeff_bytes, rate, order, big);
}
bool ff_vive_crossover_close(uint64_t raw)
{
    AudioCrossoverContext *s = ff_vive_crossover_priv(raw);
    av_freep(&s->fdsp);
    av_freep(&s->coeff);
    av_freep(&s->history);
    return true;
}
bool ff_vive_crossover_downstream(uint64_t raw, uint64_t index, uint64_t *status)
{
    *status = ff_outlink_get_status(ff_vive_crossover_ctx(raw)->outputs[index]);
    return true;
}
bool ff_vive_crossover_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(ff_vive_crossover_ctx(raw)->inputs[0],status); return true; }
bool ff_vive_crossover_receive(uint64_t raw, uint64_t *input, uint64_t *samples, uint64_t *pts, uint64_t *status)
{
    AVFrame *in = NULL;
    *status = ff_inlink_consume_frame(ff_vive_crossover_ctx(raw)->inputs[0],&in);
    *input = (uintptr_t)in;
    *samples = in ? in->nb_samples : 0;
    *pts = in ? in->pts : AV_NOPTS_VALUE;
    return true;
}
bool ff_vive_crossover_issue(uint64_t raw, uint64_t index, uint64_t count, uint64_t pts)
{
    AVFrame *f = ff_get_audio_buffer(ff_vive_crossover_ctx(raw)->outputs[index], count);
    if (!f) return false;
    f->pts = pts;
    ff_vive_crossover_priv(raw)->frames[index] = f;
    return true;
}
typedef struct {
    VCrossAudio audio;
    AudioCrossoverContext *settings;
    unsigned bands;
} VCrossJob;
bool ff_vive_crossover_render(uint64_t key, uint64_t ch)
{
    VCrossJob *j = (VCrossJob *)(uintptr_t)key;
    AudioCrossoverContext *s = j->settings;
    return vive_cx_channel((uintptr_t)&j->audio, ch, s->gain_bits, 4*j->bands,
                           av_float2int(s->level_in), s->order_opt, HAVE_BIGENDIAN);
}
static int ff_vive_crossover_worker(AVFilterContext *ctx, void *arg, int index, int workers)
{
    VCrossJob *job = arg;
    return vive_cx_slice((uintptr_t)job, job->audio.input->ch_layout.nb_channels, index, workers) ? 0 : AVERROR_BUG;
}
bool ff_vive_crossover_process(uint64_t raw, uint64_t input, uint64_t workers)
{
    AVFilterContext *ctx = ff_vive_crossover_ctx(raw);
    AudioCrossoverContext *s = ctx->priv;
    VCrossJob j = { .audio = {ff_vive_crossover_frame(input), s->frames, s->coeff, s->history, s->stride, s->fdsp},
                    .settings = s, .bands = ctx->nb_outputs };
    return ff_filter_execute(ctx, ff_vive_crossover_worker, &j, NULL, workers) >= 0;
}
bool ff_vive_crossover_drop_out(uint64_t raw, uint64_t index) { av_frame_free(&ff_vive_crossover_priv(raw)->frames[index]); return true; }
bool ff_vive_crossover_forward(uint64_t raw, uint64_t index, uint64_t *status)
{
    AudioCrossoverContext *s = ff_vive_crossover_priv(raw);
    AVFrame *f = s->frames[index];
    s->frames[index] = NULL;
    *status = ff_filter_frame(ff_vive_crossover_ctx(raw)->outputs[index], f);
    return true;
}
bool ff_vive_crossover_drop_in(uint64_t raw) { AVFrame *f = ff_vive_crossover_frame(raw); av_frame_free(&f); return true; }
bool ff_vive_crossover_ack(uint64_t raw, uint64_t *done, uint64_t *status, uint64_t *time)
{
    int rc = 0;
    int64_t pts = AV_NOPTS_VALUE;
    *done = ff_inlink_acknowledge_status(ff_vive_crossover_ctx(raw)->inputs[0], &rc, &pts);
    *status = rc;
    *time = pts;
    return true;
}
bool ff_vive_crossover_finish(uint64_t raw, uint64_t index, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(ff_vive_crossover_ctx(raw)->outputs[index], status, pts);
    return true;
}
bool ff_vive_crossover_wanted(uint64_t raw, uint64_t index, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(ff_vive_crossover_ctx(raw)->outputs[index]);
    return true;
}
bool ff_vive_crossover_request(uint64_t raw) { ff_inlink_request_frame(ff_vive_crossover_ctx(raw)->inputs[0]); return true; }

static av_cold int init(AVFilterContext *ctx)
{
    AudioCrossoverContext *s = ctx->priv;
    uint64_t code;
    s->fdsp = avpriv_float_dsp_alloc(0);
    if (!s->fdsp) return AVERROR(ENOMEM);
    return vive_cx_init((uintptr_t)ctx, (uint8_t *)s->splits_str, s->splits_str ? strlen(s->splits_str)+1 : 0,
                        (uint8_t *)s->gains_str, s->gains_str ? strlen(s->gains_str)+1 : 0,
                        s->split_bits, sizeof(s->split_bits), s->gain_bits, sizeof(s->gain_bits),
                        HAVE_BIGENDIAN, AVERROR(EINVAL), &code) ? (int)code : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const AudioCrossoverContext *s = ctx->priv;
    VCrossFormats job = { ctx,in,out };
    uint64_t code;
    return vive_cx_formats((uintptr_t)&job,s->precision,&code) ? (int)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    AudioCrossoverContext *s = ctx->priv;
    uint64_t code;
    return vive_cx_setup((uintptr_t)ctx,s->nb_splits,s->order_opt,av_get_bytes_per_sample(in->format),
                         in->sample_rate,in->ch_layout.nb_channels,HAVE_BIGENDIAN,AVERROR(ENOMEM),&code)
           ? (int)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_cx_activate((uintptr_t)ctx,ctx->nb_outputs,ctx->inputs[0]->ch_layout.nb_channels,
                            ff_filter_get_nb_threads(ctx),AVERROR(ENOMEM),FFERROR_NOT_READY,&code)
        ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_cx_close((uintptr_t)ctx); }
