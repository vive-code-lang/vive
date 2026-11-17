/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "showvolume.h"

static AVFilterContext *vsv_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static ShowVolumeContext *vsv_state(uint64_t raw) { return vsv_context(raw)->priv; }
static AVFrame *vsv_frame(uint64_t handle) { return (AVFrame *)(uintptr_t)handle; }
static size_t vsv_picture_size(const AVFrame *p)
{
    return (size_t)(p->height - 1) * p->linesize[0] + (size_t)p->width * 4;
}

bool vsv_parse(uint64_t raw, uint64_t *code)
{
    ShowVolumeContext *s = vsv_state(raw);
    *code = av_expr_parse(&s->c_expr, s->color, var_names, NULL, NULL, NULL, NULL, 0, vsv_context(raw));
    return true;
}
typedef struct { AVFilterFormatsConfig *input, *output; } VSVFormats;
bool vsv_input_format(uint64_t job, uint64_t *code)
{
    VSVFormats *formats = (VSVFormats *)(uintptr_t)job;
    static const enum AVSampleFormat values[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE };
    *code = ff_formats_ref(ff_make_sample_format_list(values), &formats->input->formats);
    return true;
}
bool vsv_output_format(uint64_t job, uint64_t *code)
{
    VSVFormats *formats = (VSVFormats *)(uintptr_t)job;
    static const enum AVPixelFormat values[] = { AV_PIX_FMT_RGBA, AV_PIX_FMT_NONE };
    *code = ff_formats_ref(ff_make_pixel_format_list(values), &formats->output->formats);
    return true;
}

bool vsv_input_storage(uint64_t raw, uint64_t channels, uint64_t width, uint64_t hop, uint64_t keep, uint64_t alpha)
{
    ShowVolumeContext *s = vsv_state(raw);
    uint8_t *levels = av_calloc(channels, 16);
    uint8_t *colors = av_calloc(channels, width * sizeof(uint32_t));
    if (!levels || !colors) {
        av_free(levels);
        av_free(colors);
        return false;
    }
    av_free(s->levels);
    av_free(s->colors);
    s->levels = levels;
    s->colors = colors;
    s->nb_samples = hop;
    s->persistent_max_frames = keep;
    s->alpha = alpha;
    return vive_show_fade_table(s->fade_table, sizeof(s->fade_table), av_double2int(s->f));
}

bool vsv_eval_color(uint64_t expr, uint64_t channel, uint64_t peak, uint64_t db, uint64_t *color)
{
    const double values[VAR_VARS_NB] = { [VAR_PEAK] = av_int2double(peak), [VAR_VOLUME] = av_int2double(db),
                                         [VAR_CHANNEL] = channel };
    *color = (uint32_t)av_expr_eval((AVExpr *)(uintptr_t)expr, values, NULL);
    return true;
}
bool vsv_gradient(uint64_t raw, uint64_t channel, uint64_t width)
{
    ShowVolumeContext *s = vsv_state(raw);
    size_t size = width * sizeof(uint32_t);
    return vive_show_gradient(s->colors + channel * size, size, channel, width, (uintptr_t)s->c_expr);
}
bool vsv_set_output(uint64_t raw, uint64_t width, uint64_t height)
{
    AVFilterLink *out = vsv_context(raw)->outputs[0];
    out->w = width;
    out->h = height;
    out->sample_aspect_ratio = (AVRational){1,1};
    ff_filter_link(out)->frame_rate = vsv_state(raw)->frame_rate;
    out->time_base = av_inv_q(vsv_state(raw)->frame_rate);
    return true;
}

bool vsv_backward(uint64_t raw, uint64_t *status) { *status = ff_outlink_get_status(vsv_context(raw)->outputs[0]); return true; }
bool vsv_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vsv_context(raw)->inputs[0], status); return true; }
bool vsv_consume(uint64_t raw, uint64_t samples, uint64_t *status, uint64_t *handle)
{
    AVFrame *in = NULL;
    *status = ff_inlink_consume_samples(vsv_context(raw)->inputs[0], samples, samples, &in);
    *handle = (uintptr_t)in;
    return true;
}
bool vsv_queued(uint64_t raw, uint64_t *samples) { *samples = ff_inlink_queued_samples(vsv_context(raw)->inputs[0]); return true; }
bool vsv_ready(uint64_t raw, uint64_t priority) { ff_filter_set_ready(vsv_context(raw), priority); return true; }
bool vsv_forward_status(uint64_t raw, uint64_t *done)
{
    AVFilterContext *ctx = vsv_context(raw);
    int status;
    int64_t pts;
    *done = ff_inlink_acknowledge_status(ctx->inputs[0], &status, &pts);
    if (*done) ff_outlink_set_status(ctx->outputs[0], status, pts);
    return true;
}
bool vsv_wanted(uint64_t raw, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vsv_context(raw)->outputs[0]); return true; }
bool vsv_request(uint64_t raw) { ff_inlink_request_frame(vsv_context(raw)->inputs[0]); return true; }

bool vsv_canvas(uint64_t raw, uint64_t *fits)
{
    AVFrame *p = vsv_state(raw)->out;
    AVFilterLink *out = vsv_context(raw)->outputs[0];
    *fits = p && p->width == out->w && p->height == out->h;
    return true;
}
bool vsv_allocate(uint64_t raw)
{
    ShowVolumeContext *s = vsv_state(raw);
    AVFilterLink *out = vsv_context(raw)->outputs[0];
    av_frame_free(&s->out);
    s->out = ff_get_video_buffer(out, out->w, out->h);
    return s->out != NULL;
}
bool vsv_background(uint64_t raw, uint64_t fresh)
{
    ShowVolumeContext *s = vsv_state(raw);
    AVFrame *p = s->out;
    return vive_show_background(p->data[0], vsv_picture_size(p), s->fade_table, sizeof(s->fade_table), p->linesize[0],
                                p->width, p->height, s->alpha, av_double2int(s->f), fresh, HAVE_BIGENDIAN);
}
bool vsv_timestamp(uint64_t raw, uint64_t frame)
{
    AVFilterContext *ctx = vsv_context(raw);
    AVFrame *p = vsv_state(raw)->out;
    p->pts = av_rescale_q(vsv_frame(frame)->pts, ctx->inputs[0]->time_base, ctx->outputs[0]->time_base);
    p->duration = 1;
    return true;
}
bool vsv_measure(uint64_t raw, uint64_t input, uint64_t ch)
{
    ShowVolumeContext *s = vsv_state(raw);
    AVFrame *p = s->out, *in = vsv_frame(input);
    size_t colors = (size_t)s->w * 4;
    return vive_show_channel(in->extended_data[ch], (size_t)in->nb_samples * sizeof(float),
                             p->data[0], vsv_picture_size(p), s->colors + colors * ch, colors, s->levels + 16 * ch, 16,
                             p->linesize[0], s->w, s->h, s->b, ch, s->orientation, s->step, s->mode,
                             s->display_scale, s->persistent_max_frames, AV_RN32(s->persistant_max_rgba), HAVE_BIGENDIAN);
}
bool vsv_release(uint64_t raw) { AVFrame *p = vsv_frame(raw); av_frame_free(&p); return true; }
bool vsv_clone(uint64_t raw, uint64_t *copy) { *copy = (uintptr_t)av_frame_clone(vsv_state(raw)->out); return *copy != 0; }
bool vsv_write_frame(uint64_t raw, uint64_t input, uint64_t *output, uint64_t *status)
{
    AVFrame *copy = vsv_frame(input);
    *status = ff_inlink_make_frame_writable(vsv_context(raw)->outputs[0], &copy);
    *output = (uintptr_t)copy;
    return true;
}
static bool vsv_label(uint64_t raw, AVFrame *p, uint64_t ch, const char *text, int value)
{
    ShowVolumeContext *s = vsv_state(raw);
    return vive_show_label(p->data[0], vsv_picture_size(p), avpriv_cga_font_get(), 256*8,
                           (const uint8_t *)text, strlen(text), p->linesize[0], p->width, p->height,
                           s->h, s->b, ch, s->orientation, value);
}
bool vsv_name(uint64_t raw, uint64_t pic, uint64_t ch)
{
    char text[64];
    AVFilterLink *in = vsv_context(raw)->inputs[0];
    enum AVChannel id = av_channel_layout_channel_from_index(&in->ch_layout, ch);
    return av_channel_name(text, sizeof(text), id) < 0 || vsv_label(raw, vsv_frame(pic), ch, text, 0);
}
bool vsv_level(uint64_t raw, uint64_t pic, uint64_t ch)
{
    char text[16];
    snprintf(text, sizeof(text), "%.2f", av_int2double(AV_RL64(vsv_state(raw)->levels + ch * 16)));
    return vsv_label(raw, vsv_frame(pic), ch, text, 1);
}
bool vsv_send(uint64_t raw, uint64_t output, uint64_t *status)
{
    *status = ff_filter_frame(vsv_context(raw)->outputs[0], vsv_frame(output));
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    ShowVolumeContext *s = ctx->priv;
    uint64_t code;
    return vive_show_start((uintptr_t)ctx, s->color != NULL, &code) ? (int)code : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VSVFormats job = { in[0], out[0] };
    uint64_t code;
    return vive_show_formats((uintptr_t)&job, &code) ? (int)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    ShowVolumeContext *s = ctx->priv;
    uint64_t code;
    return vive_show_input((uintptr_t)ctx, s->w, in->ch_layout.nb_channels, in->sample_rate,
                           s->frame_rate.num, s->frame_rate.den, av_double2int(s->draw_persistent_duration),
                           av_float2int(s->bgopacity), AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    ShowVolumeContext *s = ctx->priv;
    return vive_show_output((uintptr_t)ctx, s->w, s->h, s->b, ctx->inputs[0]->ch_layout.nb_channels, s->orientation)
               ? 0 : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    ShowVolumeContext *s = ctx->priv;
    uint64_t code;
    return vive_show_activate((uintptr_t)ctx, s->nb_samples, ctx->inputs[0]->ch_layout.nb_channels,
                              s->h, s->draw_text, s->draw_volume, AVERROR(ENOMEM), FFERROR_NOT_READY, &code)
               ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    ShowVolumeContext *s = ctx->priv;
    av_frame_free(&s->out);
    av_expr_free(s->c_expr);
    av_freep(&s->levels);
    av_freep(&s->colors);
}
