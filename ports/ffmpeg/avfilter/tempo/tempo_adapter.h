/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tempo.h"
#include "libavutil/intfloat.h"

typedef struct TempoCall {
    AVFilterContext *ctx;
    AVFrame *input;
} TempoCall;

static TempoCall *tempo_call(uint64_t job)
{
    return (TempoCall *)(uintptr_t)job;
}

static ATempoContext *tempo_priv(uint64_t job)
{
    return tempo_call(job)->ctx->priv;
}

static AVFilterLink *tempo_input(uint64_t job)
{
    return tempo_call(job)->ctx->inputs[0];
}

static AVFilterLink *tempo_output(uint64_t job)
{
    return tempo_call(job)->ctx->outputs[0];
}

static uint8_t *tempo_buffer(uint64_t job, uint64_t slot)
{
    ATempoContext *s = tempo_priv(job);
    if (slot == VTP_INPUT) return tempo_call(job)->input->data[0];
    if (slot == VTP_OUTPUT) return s->output->data[0];
    return s->buffer[slot].data;
}

bool vtp_allocate(uint64_t job, uint64_t slot, uint64_t count, uint64_t width, uint64_t clear)
{
    TempoBuffer *b = &tempo_priv(job)->buffer[slot];
    b->data = clear ? av_calloc(count,width) : av_malloc_array(count,width);
    if (b->data)
        b->bytes = count * width;
    return b->data != NULL;
}

bool vtp_release(uint64_t job, uint64_t slot)
{
    TempoBuffer *b = &tempo_priv(job)->buffer[slot];
    av_freep(&b->data);
    b->bytes = 0;
    return true;
}

bool vtp_open_plan(uint64_t job, uint64_t inverse, uint64_t length, uint64_t *status)
{
    ATempoContext *s = tempo_priv(job);
    float scale = 1.f;
    *status = av_tx_init(&s->plan[inverse], &s->transform[inverse], AV_TX_FLOAT_RDFT,
                         inverse, length, &scale, 0);
    return true;
}

bool vtp_close_plan(uint64_t job, uint64_t inverse)
{
    ATempoContext *s = tempo_priv(job);
    av_tx_uninit(&s->plan[inverse]);
    s->transform[inverse] = NULL;
    return true;
}

bool vtp_hann(uint64_t job)
{
    TempoBuffer *b = &tempo_priv(job)->buffer[VTP_HANN];
    return vive_tempo_hann(b->data,b->bytes,HAVE_BIGENDIAN);
}

bool vtp_release_output(uint64_t job)
{
    av_frame_free(&tempo_priv(job)->output);
    return true;
}

bool vtp_new_output(uint64_t job, uint64_t count, uint64_t inherit)
{
    ATempoContext *s = tempo_priv(job);
    s->output = ff_get_audio_buffer(tempo_output(job),count);
    if (s->output && inherit)
        av_frame_copy_props(s->output,tempo_call(job)->input);
    return s->output != NULL;
}

bool vtp_drop_input(uint64_t job)
{
    av_frame_free(&tempo_call(job)->input);
    return true;
}

bool vtp_first_pts(uint64_t job, uint64_t *pts)
{
    *pts = av_rescale_q(tempo_call(job)->input->pts,tempo_input(job)->time_base,tempo_output(job)->time_base);
    return true;
}

bool vtp_rescale_samples(uint64_t job, uint64_t count, uint64_t *ticks)
{
    AVFilterLink *out = tempo_output(job);
    *ticks = av_rescale_q(count, (AVRational){1,out->sample_rate}, out->time_base);
    return true;
}

bool vtp_send(uint64_t job, uint64_t count, uint64_t pts, uint64_t *status)
{
    AVFilterLink *link = tempo_output(job);
    ATempoContext *s = tempo_priv(job);
    AVFrame *out = s->output;
    s->output = NULL;
    out->sample_rate = link->sample_rate;
    out->nb_samples = count;
    out->pts = pts;
    *status = ff_filter_frame(link,out);
    return true;
}

bool vtp_copy(uint64_t job, uint64_t src, uint64_t from, uint64_t dst, uint64_t to, uint64_t bytes)
{
    memcpy(tempo_buffer(job,dst)+to, tempo_buffer(job,src)+from, bytes);
    return true;
}

bool vtp_zero(uint64_t job, uint64_t dst, uint64_t at, uint64_t bytes)
{
    memset(tempo_buffer(job,dst)+at,0,bytes);
    return true;
}

bool vtp_downmix(uint64_t job, uint64_t frag, uint64_t count)
{
    TempoBuffer *buffers = tempo_priv(job)->buffer;
    const TempoBuffer *input = &buffers[VTP_FRAGMENT + frag];
    TempoBuffer *mono = &buffers[VTP_MONO + frag];
    AVFilterLink *in = tempo_input(job);
    return vive_tempo_downmix(input->data, input->bytes, mono->data, mono->bytes,
                              in->format, in->ch_layout.nb_channels, count, HAVE_BIGENDIAN);
}

bool vtp_forward_fft(uint64_t job, uint64_t frag)
{
    ATempoContext *s = tempo_priv(job);
    s->transform[0](s->plan[0],s->buffer[VTP_SPECTRUM + frag].data,s->buffer[VTP_MONO + frag].data,sizeof(float));
    return true;
}

bool vtp_product(uint64_t job, uint64_t prev, uint64_t curr)
{
    TempoBuffer *buffers = tempo_priv(job)->buffer;
    const TempoBuffer *a = &buffers[VTP_SPECTRUM + prev], *b = &buffers[VTP_SPECTRUM + curr];
    TempoBuffer *out = &buffers[VTP_CROSS_SPECTRUM];
    return vive_tempo_product(a->data, a->bytes, b->data, b->bytes, out->data, out->bytes, HAVE_BIGENDIAN);
}

bool vtp_inverse_fft(uint64_t job)
{
    ATempoContext *s = tempo_priv(job);
    s->transform[1](s->plan[1],s->buffer[VTP_CORRELATION].data,s->buffer[VTP_CROSS_SPECTRUM].data,sizeof(AVComplexFloat));
    return true;
}

bool vtp_peak(uint64_t job, uint64_t window, uint64_t drift, uint64_t *correction)
{
    TempoBuffer *b = &tempo_priv(job)->buffer[VTP_CORRELATION];
    return vive_tempo_peak(b->data,b->bytes,window,drift,HAVE_BIGENDIAN,correction);
}

bool vtp_blend(uint64_t job, uint64_t prev, uint64_t curr, uint64_t ia, uint64_t ib,
               uint64_t target, uint64_t count, uint64_t prefix)
{
    ATempoContext *s = tempo_priv(job);
    AVFilterLink *in = tempo_input(job);
    size_t stride = (size_t)in->ch_layout.nb_channels * av_get_bytes_per_sample(in->format);
    size_t bytes = count * stride, weights = count * sizeof(float);
    return vive_tempo_blend(s->buffer[VTP_FRAGMENT + prev].data + ia*stride,bytes,
                            s->buffer[VTP_FRAGMENT + curr].data + ib*stride,bytes,
                            s->buffer[VTP_HANN].data + ia*sizeof(float),weights,
                            s->buffer[VTP_HANN].data + ib*sizeof(float),weights,
                            s->output->data[0] + target*stride,bytes,
                            in->format,in->ch_layout.nb_channels,prefix,HAVE_BIGENDIAN);
}

static av_cold int init(AVFilterContext *ctx)
{
    return 0;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    TempoCall call = { .ctx = ctx };
    vive_tempo_release((uintptr_t)&call);
}

static int config_props(AVFilterLink *in)
{
    ATempoContext *s = in->dst->priv;
    TempoCall call = { .ctx = in->dst };
    uint64_t status;
    size_t stride = (size_t)in->ch_layout.nb_channels * av_get_bytes_per_sample(in->format);
    return vive_tempo_config(s->state, sizeof(s->state),(uintptr_t)&call,in->sample_rate,stride,AVERROR(ENOMEM),&status)
           ? (int)status : AVERROR_BUG;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    ATempoContext *s = in->dst->priv;
    TempoCall call = { .ctx = in->dst, .input = frame };
    uint64_t status;
    return vive_tempo_frame(s->state,sizeof(s->state),(uintptr_t)&call,frame->nb_samples,
                            av_double2int(s->tempo),AVERROR(ENOMEM),&status) ? (int)status : AVERROR_BUG;
}

static int request_frame(AVFilterLink *out)
{
    ATempoContext *s = out->src->priv;
    TempoCall call = { .ctx = out->src };
    int upstream = ff_request_frame(out->src->inputs[0]);
    uint64_t status;
    return vive_tempo_request(s->state,sizeof(s->state),(uintptr_t)&call,upstream,AVERROR_EOF,
                              av_double2int(s->tempo),AVERROR(ENOMEM),&status) ? (int)status : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg,
                           char *res, int res_len, int flags)
{
    ATempoContext *s = ctx->priv;
    int ret = ff_filter_process_command(ctx,cmd,arg,res,res_len,flags);
    if (ret < 0)
        return ret;
    return vive_tempo_origin(s->state,sizeof(s->state)) ? 0 : AVERROR_BUG;
}
