/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_limiter.h"

static AVFilterContext *vli_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *vli_frame(uint64_t raw)           { return (AVFrame *)(uintptr_t)raw; }
static AudioLimiterContext *vli_state(uint64_t raw) { return vli_context(raw)->priv; }
static int filter_frame(AVFilterLink *in, AVFrame *input);

bool vli_allocate(uint64_t raw, uint64_t slots)
{
    AudioLimiterContext *s = vli_state(raw);
    /* Eight bytes per delayed sample and twelve per event (position, slope).
     * The event reset also writes the sentinel following its first slot. */
    uint8_t *storage = av_calloc(slots + 1, 20);
    AVFifo *fifo = av_fifo_alloc2(8, sizeof(MetaItem), AV_FIFO_FLAG_AUTO_GROW);
    if (!storage || !fifo) {
        av_free(storage);
        av_fifo_freep2(&fifo);
        return false;
    }
    av_free(s->storage);
    av_fifo_freep2(&s->fifo);
    s->storage = storage;
    s->slots = slots;
    s->fifo = fifo;
    return true;
}

bool vli_small_attack(uint64_t raw)
{
    av_log(vli_context(raw), AV_LOG_ERROR, "Attack is too small.\n");
    return true;
}
bool vli_free_ring(uint64_t raw) { av_freep(&vli_state(raw)->storage); return true; }
bool vli_free_fifo(uint64_t raw) { av_fifo_freep2(&vli_state(raw)->fifo); return true; }

bool vli_output(uint64_t raw, uint64_t input, uint64_t *out)
{
    AVFrame *frame = ff_get_audio_buffer(vli_context(raw)->outputs[0], vli_frame(input)->nb_samples);
    *out = (uintptr_t)frame;
    return frame != NULL;
}
bool vli_properties(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vli_frame(output), vli_frame(input));
    return true;
}

bool vli_audio(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterContext *ctx = vli_context(raw);
    AudioLimiterContext *s = ctx->priv;
    AVFrame *f = vli_frame(input);
    uint8_t *src = f->data[0], *dst = vli_frame(output)->data[0];
    unsigned ch = ctx->inputs[0]->ch_layout.nb_channels;
    size_t len = (size_t)f->nb_samples * ch * sizeof(double);
    return vive_limiter_audio(src == dst ? NULL : src, src == dst ? 0 : len, dst, len,
                              s->storage, s->slots * 8, s->storage + s->slots * 8, (s->slots + 1) * 12,
                              s->engine, sizeof(s->engine), ch, ctx->inputs[0]->sample_rate,
                              av_double2int(s->release), av_double2int(s->limit), av_double2int(s->level_in),
                              av_double2int(s->level_out), av_double2int(s->asc_coeff),
                              s->auto_release, s->auto_level, HAVE_BIGENDIAN);
}

bool vli_enqueue(uint64_t raw, uint64_t pts, uint64_t count)
{
    MetaItem m = { (int64_t)pts, (int)count };
    av_fifo_write(vli_state(raw)->fifo, &m, 1);
    return true;
}

bool vli_dequeue(uint64_t raw, uint64_t fallback, uint64_t count, uint64_t *pts, uint64_t *samples)
{
    MetaItem m = { (int64_t)fallback, (int)count };
    av_fifo_read(vli_state(raw)->fifo, &m, 1);
    *pts = m.pts; *samples = m.nb_samples;
    return true;
}

bool vli_crop(uint64_t raw, uint64_t skip, uint64_t count)
{
    AVFrame *f = vli_frame(raw);
    size_t channels = f->ch_layout.nb_channels;
    if (!vive_limiter_crop(f->extended_data[0], f->nb_samples * channels * sizeof(double),
                           skip, count, channels))
        return false;
    f->nb_samples = count;
    return true;
}
bool vli_geometry(uint64_t raw, uint64_t *pts, uint64_t *rate)
{
    AVFrame *f = vli_frame(raw);
    *pts = f->pts; *rate = f->sample_rate;
    return true;
}
bool vli_stamp(uint64_t raw, uint64_t pts) { vli_frame(raw)->pts = pts; return true; }
bool vli_release(uint64_t raw)
{
    AVFrame *f = vli_frame(raw);
    av_frame_free(&f);
    return true;
}
bool vli_submit(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(vli_context(raw)->outputs[0], vli_frame(frame));
    return true;
}
bool vli_pull(uint64_t raw, uint64_t *code)
{
    *code = ff_request_frame(vli_context(raw)->inputs[0]);
    return true;
}
bool vli_silence(uint64_t raw, uint64_t wanted, uint64_t *out, uint64_t *samples)
{
    AVFrame *f = ff_get_audio_buffer(vli_context(raw)->outputs[0], wanted);
    if (!f)
        return false;
    *out = (uintptr_t)f; *samples = f->nb_samples;
    return true;
}
bool vli_filter_pad(uint64_t raw, uint64_t shell, uint64_t *code)
{
    *code = filter_frame(vli_context(raw)->inputs[0], vli_frame(shell));
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    AudioLimiterContext *s = ctx->priv;
    uint64_t attack, release, coeff;
    if (!vive_limiter_init(s->engine, sizeof(s->engine), av_double2int(s->attack),
                           av_double2int(s->release), av_double2int(s->asc_coeff), &attack, &release, &coeff))
        return AVERROR_BUG;
    s->attack = av_int2double(attack);
    s->release = av_int2double(release);
    s->asc_coeff = av_int2double(coeff);
    return 0;
}
static int config_input(AVFilterLink *in)
{
    AudioLimiterContext *s = in->dst->priv;
    uint64_t code;
    bool ok = vive_limiter_config((uintptr_t)in->dst, s->timing, sizeof(s->timing), in->sample_rate,
                                  in->ch_layout.nb_channels, av_double2int(s->attack), s->latency,
                                  AV_NOPTS_VALUE, AVERROR(ENOMEM), AVERROR(EINVAL), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *input)
{
    AudioLimiterContext *s = in->dst->priv;
    uint64_t code;
    bool ok = vive_limiter_frame((uintptr_t)in->dst, s->timing, sizeof(s->timing), (uintptr_t)input,
                                 av_frame_is_writable(input), input->nb_samples, input->pts,
                                 in->time_base.num, in->time_base.den, AV_NOPTS_VALUE, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int request_frame(AVFilterLink *out)
{
    AudioLimiterContext *s = out->src->priv;
    uint64_t code;
    bool ok = vive_limiter_request((uintptr_t)out->src, s->timing, sizeof(s->timing),
                                   AVERROR_EOF, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    vive_limiter_uninit((uintptr_t)ctx);
}
