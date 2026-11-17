/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <dialoguenhance.h>
#include "libavutil/intfloat.h"

static AVFilterLink *vde_link(uint64_t link) { return (AVFilterLink *)(uintptr_t)link; }
static AVFrame *vde_frame(uint64_t frame) { return (AVFrame *)(uintptr_t)frame; }
static AudioDialogueEnhanceContext *vde_filter(uint64_t link) { return vde_link(link)->dst->priv; }
static AVFilterLink *vde_out(uint64_t link) { return vde_link(link)->dst->outputs[0]; }
static size_t vde_width(uint64_t link) { return av_get_bytes_per_sample(vde_link(link)->format); }

static AVFrame **vde_slot(AudioDialogueEnhanceContext *s, unsigned slot)
{
    AVFrame **slots[] = { &s->in_frame, &s->center_frame, &s->out_dist_frame, &s->windowed_frame,
                          &s->windowed_out, &s->windowed_prev };
    return slots[slot];
}
bool vde_sin32(uint64_t x, uint64_t *y) { *y = av_float2int(sinf(av_int2float(x))); return true; }
bool vde_sin64(uint64_t x, uint64_t *y) { *y = av_double2int(sin(av_int2double(x))); return true; }
bool vde_hypot32(uint64_t x, uint64_t y, uint64_t *v)
{
    *v = av_float2int(hypotf(av_int2float(x), av_int2float(y)));
    return true;
}
bool vde_hypot64(uint64_t x, uint64_t y, uint64_t *v)
{
    *v = av_double2int(hypot(av_int2double(x), av_int2double(y)));
    return true;
}

#define VDE_WORKER(stage) (vde_width(link) == 4 ? vive_dialogue_##stage##32 : vive_dialogue_##stage##64)

bool vde_dimensions(uint64_t link, uint64_t size, uint64_t hop)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    s->fft_size = size;
    s->overlap = hop;
    return true;
}
bool vde_reserve_frame(uint64_t link, uint64_t slot, uint64_t count)
{
    AVFrame **frame = vde_slot(vde_filter(link), slot);
    *frame = ff_get_audio_buffer(vde_link(link), count);
    return *frame != NULL;
}
bool vde_window(uint64_t link, uint64_t *scale)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    size_t width = vde_width(link);
    s->window = av_calloc(s->fft_size, width);
    return s->window && VDE_WORKER(window)(s->window, s->fft_size * width, HAVE_BIGENDIAN, scale);
}
bool vde_start_tx(uint64_t link, uint64_t slot, uint64_t scale, uint64_t *status)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    bool inverse = slot == 2, single = vde_width(link) == 4;
    float f = inverse ? av_int2float(scale) : 1.F;
    double d = inverse ? av_int2double(scale) : 1.;
    AVTXContext **tx = inverse ? &s->itx_ctx : &s->tx_ctx[slot];
    av_tx_fn *func = inverse ? &s->itx_fn : &s->tx_fn;
    *status = (int64_t)av_tx_init(tx, func, single ? AV_TX_FLOAT_RDFT : AV_TX_DOUBLE_RDFT,
                                  inverse, s->fft_size, single ? (void *)&f : (void *)&d, 0);
    return true;
}
bool vde_free_window(uint64_t ctx)
{
    AudioDialogueEnhanceContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_freep(&s->window);
    return true;
}
bool vde_free_frame(uint64_t ctx, uint64_t slot)
{
    AudioDialogueEnhanceContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_frame_free(vde_slot(s, slot));
    return true;
}
bool vde_free_tx(uint64_t ctx, uint64_t slot)
{
    AudioDialogueEnhanceContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_tx_uninit(slot == 2 ? &s->itx_ctx : &s->tx_ctx[slot]);
    return true;
}
bool vde_new(uint64_t link, uint64_t hop, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vde_out(link), hop);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vde_drop(uint64_t raw)
{
    AVFrame *frame = vde_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vde_analyse(uint64_t link, uint64_t source, uint64_t target, uint64_t ch)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    AVFrame *in = vde_frame(source);
    size_t width = vde_width(link), n = s->fft_size * width;
    return VDE_WORKER(analysis)(in->extended_data[ch], in->nb_samples * width, s->window, n,
                                s->in_frame->extended_data[ch], n, s->windowed_frame->extended_data[ch], n,
                                vde_frame(target)->extended_data[ch], s->overlap * width, HAVE_BIGENDIAN);
}
bool vde_transform(uint64_t link, uint64_t slot)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    size_t width = vde_width(link);
    if (slot == 2)
        s->itx_fn(s->itx_ctx, s->windowed_out->extended_data[0], s->center_frame->extended_data[0], 2 * width);
    else
        s->tx_fn(s->tx_ctx[slot], s->windowed_out->extended_data[slot], s->windowed_frame->extended_data[slot], width);
    return true;
}
bool vde_spectral(uint64_t link)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    size_t width = vde_width(link), n = (s->fft_size + 2) * width;
    uint64_t prior = width == 4 ? av_float2int(s->prev_vad_float) : av_double2int(s->prev_vad_double);
    uint64_t next;
    if (!VDE_WORKER(spectrum)(s->windowed_out->extended_data[0], n, s->windowed_out->extended_data[1], n,
                              s->center_frame->extended_data[0], n, s->windowed_prev->extended_data[0], n,
                              s->windowed_prev->extended_data[1], n, s->center_frame->extended_data[1], n,
                              av_double2int(s->original), av_double2int(s->enhance), av_double2int(s->voice),
                              prior, HAVE_BIGENDIAN, &next))
        return false;
    if (width == 4) s->prev_vad_float = av_int2float(next);
    else s->prev_vad_double = av_int2double(next);
    return true;
}
bool vde_synthesize(uint64_t link, uint64_t target)
{
    AudioDialogueEnhanceContext *s = vde_filter(link);
    size_t width = vde_width(link), n = s->fft_size * width;
    return VDE_WORKER(synthesis)(s->windowed_out->extended_data[0], n, s->window, n,
                                 s->out_dist_frame->extended_data[0], n,
                                 vde_frame(target)->extended_data[2], s->overlap * width,
                                 vde_link(link)->dst->is_disabled, HAVE_BIGENDIAN);
}
bool vde_properties(uint64_t source, uint64_t target)
{
    AVFrame *in = vde_frame(source), *out = vde_frame(target);
    av_frame_copy_props(out, in);
    out->nb_samples = in->nb_samples;
    return true;
}
bool vde_offer(uint64_t link, uint64_t frame, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(vde_out(link), vde_frame(frame));
    return true;
}
bool vde_output_status(uint64_t link, uint64_t *code)
{
    *code = (int64_t)ff_outlink_get_status(vde_out(link));
    return true;
}
bool vde_stop_input(uint64_t link, uint64_t code)
{
    ff_inlink_set_status(vde_link(link), (int)(int64_t)code);
    return true;
}
bool vde_take(uint64_t link, uint64_t hop, uint64_t *src, uint64_t *why)
{
    AVFrame *in = NULL;
    int ret = ff_inlink_consume_samples(vde_link(link), hop, hop, &in);
    if (ret < 0) { *why = (int64_t)ret; return false; }
    *src = (uintptr_t)in;
    return true;
}
bool vde_ack(uint64_t link, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t timestamp;
    if (!ff_inlink_acknowledge_status(vde_link(link), &status, &timestamp)) return false;
    *code = (int64_t)status;
    *pts = timestamp;
    return true;
}
bool vde_publish(uint64_t link, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vde_out(link), (int)(int64_t)code, (int64_t)pts);
    return true;
}
bool vde_queued(uint64_t link, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vde_link(link));
    return true;
}
bool vde_ready(uint64_t link) { ff_filter_set_ready(vde_link(link)->dst, 10); return true; }
bool vde_wanted(uint64_t link) { return ff_outlink_frame_wanted(vde_out(link)); }
bool vde_request(uint64_t link) { ff_inlink_request_frame(vde_link(link)); return true; }

static int config_input(AVFilterLink *inlink)
{
    uint64_t status;
    return vive_dialogue_config((uintptr_t)inlink, inlink->sample_rate, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioDialogueEnhanceContext *s = ctx->priv;
    uint64_t status;
    return vive_dialogue_activate((uintptr_t)ctx->inputs[0], s->overlap, AVERROR(ENOMEM), AVERROR_BUG, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_dialogue_close((uintptr_t)ctx); }
