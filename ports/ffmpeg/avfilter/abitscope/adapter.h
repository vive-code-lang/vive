/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abitscope.h"

static AVFilterContext *vbt_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioBitScopeContext *vbt_state(uint64_t raw) { return vbt_context(raw)->priv; }
static AVFrame *vbt_frame(uint64_t handle) { return (AVFrame *)(uintptr_t)handle; }
static size_t vbt_picture_size(const AVFrame *p)
{
    return (size_t)(p->height - 1) * p->linesize[0] + (size_t)p->width * 4;
}

typedef struct { AVFilterFormatsConfig *input, *output; } VBTFormats;
bool vbt_input_formats(uint64_t job, uint64_t *code)
{
    VBTFormats *formats = (VBTFormats *)(uintptr_t)job;
    static const enum AVSampleFormat values[] = { AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P, AV_SAMPLE_FMT_U8P, AV_SAMPLE_FMT_S64P, AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE };
    *code = ff_formats_ref(ff_make_sample_format_list(values), &formats->input->formats);
    return true;
}
bool vbt_output_formats(uint64_t job, uint64_t *code)
{
    VBTFormats *formats = (VBTFormats *)(uintptr_t)job;
    static const enum AVPixelFormat values[] = { AV_PIX_FMT_RGBA, AV_PIX_FMT_NONE };
    *code = ff_formats_ref(ff_make_pixel_format_list(values), &formats->output->formats);
    return true;
}

bool vbt_parse(uint64_t raw, const uint8_t *token, size_t length, uint64_t *rgba)
{
    uint8_t parsed[4] = {255,255,255,255};
    av_parse_color(parsed, (const char *)token, length, vbt_context(raw));
    *rgba = AV_RL32(parsed);
    return true;
}
bool vbt_configure(uint64_t raw, uint64_t hop, uint64_t channels)
{
    AudioBitScopeContext *s = vbt_state(raw);
    uint8_t *colors = av_malloc_array(channels,4);
    if (!colors) return false;
    av_free(s->fg);
    s->fg = colors;
    s->nb_channels = channels;
    s->nb_samples = hop;
    return vive_bit_colors(raw,(const uint8_t *)s->colors,strlen(s->colors),colors,channels*4,channels);
}

bool vbt_backward(uint64_t raw, uint64_t *status) { *status = ff_outlink_get_status(vbt_context(raw)->outputs[0]); return true; }
bool vbt_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vbt_context(raw)->inputs[0], status); return true; }
bool vbt_consume(uint64_t raw, uint64_t samples, uint64_t *handle, uint64_t *status)
{
    AVFrame *in = NULL;
    *status = ff_inlink_consume_samples(vbt_context(raw)->inputs[0], samples, samples, &in);
    *handle = (uintptr_t)in;
    return true;
}
bool vbt_forward_status(uint64_t raw, uint64_t *done)
{
    AVFilterContext *ctx = vbt_context(raw);
    int status;
    int64_t pts;
    *done = ff_inlink_acknowledge_status(ctx->inputs[0], &status, &pts);
    if (*done) ff_outlink_set_status(ctx->outputs[0], status, pts);
    return true;
}
bool vbt_wanted(uint64_t raw, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vbt_context(raw)->outputs[0]); return true; }
bool vbt_request(uint64_t raw) { ff_inlink_request_frame(vbt_context(raw)->inputs[0]); return true; }

bool vbt_cached(uint64_t raw, uint64_t *has) { *has = vbt_state(raw)->outpicref != NULL; return true; }
bool vbt_allocate(uint64_t raw, uint64_t *handle)
{
    AVFilterLink *out = vbt_context(raw)->outputs[0];
    *handle = (uintptr_t)ff_get_video_buffer(out, out->w, out->h);
    return *handle != 0;
}
bool vbt_clear(uint64_t raw, uint64_t handle)
{
    AVFrame *p = vbt_frame(handle);
    return vive_bit_clear(p->data[0],vbt_picture_size(p),p->linesize[0],p->width,p->height);
}
bool vbt_cache(uint64_t raw, uint64_t handle) { vbt_state(raw)->outpicref = vbt_frame(handle); return true; }
bool vbt_writable(uint64_t raw, uint64_t *code)
{
    *code = ff_inlink_make_frame_writable(vbt_context(raw)->outputs[0],&vbt_state(raw)->outpicref);
    return true;
}
bool vbt_clone(uint64_t raw, uint64_t *handle)
{
    *handle = (uintptr_t)av_frame_clone(vbt_state(raw)->outpicref);
    return *handle != 0;
}
bool vbt_clock(uint64_t raw, uint64_t dst, uint64_t src)
{
    AVFilterContext *ctx = vbt_context(raw);
    AVFrame *out = vbt_frame(dst);
    out->pts = av_rescale_q(vbt_frame(src)->pts,ctx->inputs[0]->time_base,ctx->outputs[0]->time_base);
    out->duration = 1;
    out->sample_aspect_ratio = (AVRational){1,1};
    return true;
}
bool vbt_draw(uint64_t raw, uint64_t input, uint64_t output, uint64_t ch, uint64_t pos)
{
    AudioBitScopeContext *s = vbt_state(raw);
    AVFrame *in = vbt_frame(input), *out = vbt_frame(output);
    int bytes = av_get_bytes_per_sample(in->format);
    return vive_bit_channel(in->extended_data[ch],(size_t)in->nb_samples*bytes,out->data[0],vbt_picture_size(out),
                            s->counts,sizeof(s->counts),out->linesize[0],out->width,out->height,s->nb_channels,ch,
                            8*bytes,s->mode,pos,AV_RL32(s->fg+ch*4),HAVE_BIGENDIAN);
}
bool vbt_release(uint64_t raw) { AVFrame *frame = vbt_frame(raw); av_frame_free(&frame); return true; }
bool vbt_submit(uint64_t raw, uint64_t frame, uint64_t *code) { *code=ff_filter_frame(vbt_context(raw)->outputs[0],vbt_frame(frame)); return true; }
bool vbt_dispose(uint64_t raw)
{
    AudioBitScopeContext *s = vbt_state(raw);
    av_frame_free(&s->outpicref);
    av_freep(&s->fg);
    return true;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VBTFormats job = { in[0], out[0] };
    uint64_t code;
    return vive_bit_formats((uintptr_t)&job, &code) ? (int)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AudioBitScopeContext *s=in->dst->priv;
    uint64_t code;
    return vive_bit_config((uintptr_t)in->dst,in->sample_rate,s->frame_rate.num,s->frame_rate.den,in->ch_layout.nb_channels,
                           AVERROR(ENOMEM),&code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    AudioBitScopeContext *s=out->src->priv;
    out->w=s->w;
    out->h=s->h;
    ff_filter_link(out)->frame_rate=s->frame_rate;
    out->time_base=av_inv_q(s->frame_rate);
    out->sample_aspect_ratio=(AVRational){1,1};
    return 0;
}
static int activate(AVFilterContext *ctx)
{
    AudioBitScopeContext *s=ctx->priv;
    uint64_t code;
    return vive_bit_activate((uintptr_t)ctx,s->state,sizeof(s->state),s->nb_samples,s->nb_channels,s->h,s->mode,
                             AVERROR(ENOMEM),FFERROR_NOT_READY,&code) ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_bit_uninit((uintptr_t)ctx); }
