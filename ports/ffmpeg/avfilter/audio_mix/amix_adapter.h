/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg audio mixer, Copyright (c) 2012 Justin Ruggles. */
#include "libavutil/intfloat.h"
#include "amix.h"
#include "amix_precision.h"
#include "audio_planes.h"

static AVFilterContext *vam_filter(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AVFrame *vam_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }
static MixContext *vam_mix(uint64_t h) { return vam_filter(h)->priv; }

bool vam_downstream(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(vam_filter(h)->outputs[0]);
    return true;
}

bool vam_stop_input(uint64_t h, uint64_t index, uint64_t code)
{
    ff_inlink_set_status(vam_filter(h)->inputs[index], (int)code);
    return true;
}

bool vam_consume(uint64_t h, uint64_t index, uint64_t *raw)
{
    AVFrame *frame = NULL;
    ff_inlink_consume_frame(vam_filter(h)->inputs[index], &frame);
    *raw = (uintptr_t)frame;
    return true;
}

bool vam_queue_time(uint64_t h, uint64_t frame, uint64_t *code)
{
    AVFilterContext *ctx = vam_filter(h);
    AVFrame *in = vam_frame(frame);
    int64_t pts = av_rescale_q(in->pts, ctx->inputs[0]->time_base, ctx->outputs[0]->time_base);
    *code = frame_list_add_frame(vam_mix(h)->frame_list, in->nb_samples, pts);
    return true;
}

bool vam_queue_audio(uint64_t h, uint64_t index, uint64_t frame, uint64_t *code)
{
    AVFrame *in = vam_frame(frame);
    *code = av_audio_fifo_write(vam_mix(h)->fifos[index], (void **)in->extended_data, in->nb_samples);
    return true;
}

bool vam_free(uint64_t raw)
{
    AVFrame *frame = vam_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vam_state(uint64_t h, uint64_t index, uint64_t *flags)
{
    *flags = vam_mix(h)->input_state[index];
    return true;
}

bool vam_set_state(uint64_t h, uint64_t index, uint64_t flags)
{
    vam_mix(h)->input_state[index] = flags;
    return true;
}

bool vam_available(uint64_t h, uint64_t index, uint64_t *count)
{
    *count = av_audio_fifo_size(vam_mix(h)->fifos[index]);
    return true;
}

bool vam_timeline_size(uint64_t h, uint64_t *count)
{
    *count = vam_mix(h)->frame_list->nb_samples;
    return true;
}

bool vam_first_time(uint64_t h, uint64_t *present, uint64_t *count, uint64_t *pts)
{
    FrameList *q = vam_mix(h)->frame_list;
    FrameInfo *first = q ? q->list : NULL;
    *present = first != NULL;
    *count = first ? first->nb_samples : 0;
    *pts = first ? first->pts : AV_NOPTS_VALUE;
    return true;
}

bool vam_pop_time(uint64_t h)
{
    FrameList *q = vam_mix(h)->frame_list;
    FrameInfo *first = q->list;
    q->list = first->next;
    if (!q->list)
        q->end = NULL;
    q->nb_samples -= first->nb_samples;
    q->nb_frames--;
    av_free(first);
    return true;
}

bool vam_trim_time(uint64_t h, uint64_t count)
{
    FrameList *q = vam_mix(h)->frame_list;
    q->list->nb_samples -= count;
    q->list->pts += count;
    q->nb_samples -= count;
    return true;
}

bool vam_next_time(uint64_t h, uint64_t *pts)
{
    *pts = vam_mix(h)->next_pts;
    return true;
}

bool vam_set_time(uint64_t h, uint64_t pts)
{
    vam_mix(h)->next_pts = pts;
    return true;
}

bool vam_publish(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vam_filter(h)->outputs[0], (int)code, (int64_t)pts);
    return true;
}

bool vam_scale_inputs(uint64_t h, uint64_t count)
{
    MixContext *s = vam_mix(h);
    size_t bytes = s->nb_inputs * sizeof(float);
    return vive_amix_scales(s->input_state, s->nb_inputs, (const uint8_t *)s->weights, bytes,
                            (uint8_t *)s->scale_norm, bytes, (uint8_t *)s->input_scale, bytes,
                            av_float2int(s->weight_sum), av_float2int(s->dropout_transition),
                            s->sample_rate, count, s->normalize, HAVE_BIGENDIAN);
}

bool vam_allocate(uint64_t h, uint64_t count, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(vam_filter(h)->outputs[0], count);
    return true;
}

bool vam_read_audio(uint64_t h, uint64_t index, uint64_t frame, uint64_t count)
{
    av_audio_fifo_read(vam_mix(h)->fifos[index], (void **)vam_frame(frame)->extended_data, count);
    return true;
}

bool vam_planes(uint64_t h, uint64_t *count)
{
    MixContext *s = vam_mix(h);
    *count = s->planar ? s->nb_channels : 1;
    return true;
}

bool vam_sum_plane(uint64_t h, uint64_t index, uint64_t dest, uint64_t source, uint64_t plane)
{
    MixContext *s = vam_mix(h);
    AVFrame *out = vam_frame(dest), *in = vam_frame(source);
    size_t width = av_get_bytes_per_sample(out->format);
    size_t samples = (size_t)out->nb_samples * (s->planar ? 1 : s->nb_channels);
    AVFrame *frames[] = {in, out};
    size_t bytes = mix_plane_bytes(frames, FF_ARRAY_ELEMS(frames), plane, samples * width, width);
    return vive_amix_accumulate(in->extended_data[plane], bytes, out->extended_data[plane], bytes,
                                width, HAVE_BIGENDIAN, av_float2int(s->input_scale[index]), s->mac_profile);
}

bool vam_send(uint64_t h, uint64_t raw, uint64_t pts, uint64_t *code)
{
    AVFilterLink *outlink = vam_filter(h)->outputs[0];
    AVFrame *frame = vam_frame(raw);
    frame->pts = pts;
    frame->duration = av_rescale_q(frame->nb_samples, (AVRational){1, outlink->sample_rate}, outlink->time_base);
    *code = ff_filter_frame(outlink, frame);
    return true;
}

bool vam_ack(uint64_t h, uint64_t index, uint64_t *code, uint64_t *stamp)
{
    int status = 0;
    int64_t pts = AV_NOPTS_VALUE;
    ff_inlink_acknowledge_status(vam_filter(h)->inputs[index], &status, &pts);
    *code = status;
    *stamp = pts;
    return true;
}

bool vam_wanted(uint64_t h, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vam_filter(h)->outputs[0]);
    return true;
}

bool vam_request(uint64_t h, uint64_t index)
{
    ff_inlink_request_frame(vam_filter(h)->inputs[index]);
    return true;
}

bool vam_parse_one(uint64_t h, uint64_t offset, uint64_t *bits, uint64_t *tail, uint64_t *separator)
{
    const char *start = vam_mix(h)->weights_str;
    char *end;
    *bits = av_double2int(av_strtod(start + offset, &end));
    *tail = end - start;
    *separator = (uint8_t)*end;
    return true;
}

bool vam_write_weight(uint64_t h, uint64_t index, uint64_t bits)
{
    vam_mix(h)->weights[index] = av_int2float(bits);
    return true;
}

bool vam_append_pad(uint64_t h, uint64_t index, uint64_t *code)
{
    AVFilterPad pad = { .type = AVMEDIA_TYPE_AUDIO, .name = av_asprintf("input%d", (int)index) };
    *code = pad.name ? ff_append_inpad_free_name(vam_filter(h), &pad) : AVERROR(ENOMEM);
    return true;
}

bool vam_prepare_dsp_weights(uint64_t h)
{
    MixContext *s = vam_mix(h);
    s->fdsp = avpriv_float_dsp_alloc(0);
    if (!s->fdsp)
        return false;
    s->weights = av_calloc(s->nb_inputs, sizeof(*s->weights));
    return s->weights != NULL;
}

bool vam_prepare_storage(uint64_t h)
{
    MixContext *s = vam_mix(h);
    AVFilterLink *out = vam_filter(h)->outputs[0];
    s->planar = av_sample_fmt_is_planar(out->format);
    s->sample_rate = out->sample_rate;
    out->time_base = (AVRational){ 1, out->sample_rate };
    s->next_pts = AV_NOPTS_VALUE;
    s->frame_list = av_mallocz(sizeof(*s->frame_list));
    if (!s->frame_list)
        return false;
    s->fifos = av_calloc(s->nb_inputs, sizeof(*s->fifos));
    s->nb_channels = out->ch_layout.nb_channels;
    return s->fifos && amix_mac_profile(s->fdsp, av_get_packed_sample_fmt(out->format) == AV_SAMPLE_FMT_DBL,
                                        &s->mac_profile);
}

bool vam_allocate_fifo(uint64_t h, uint64_t index)
{
    MixContext *s = vam_mix(h);
    s->fifos[index] = av_audio_fifo_alloc(vam_filter(h)->outputs[0]->format, s->nb_channels, 1024);
    return s->fifos[index] != NULL;
}

bool vam_prepare_levels(uint64_t h)
{
    MixContext *s = vam_mix(h);
    s->input_state = av_malloc(s->nb_inputs);
    if (!s->input_state)
        return false;
    memset(s->input_state, INPUT_ON, s->nb_inputs);
    s->input_scale = av_calloc(s->nb_inputs, sizeof(*s->input_scale));
    s->scale_norm = av_calloc(s->nb_inputs, sizeof(*s->scale_norm));
    return s->input_scale && s->scale_norm;
}

bool vam_reset_scales(uint64_t h)
{
    MixContext *s = vam_mix(h);
    size_t bytes = s->nb_inputs * sizeof(float);
    return vive_amix_reset_scales((const uint8_t *)s->weights, bytes, (uint8_t *)s->scale_norm, bytes,
                                  av_float2int(s->weight_sum), HAVE_BIGENDIAN);
}

bool vam_report_format(uint64_t h)
{
    MixContext *s = vam_mix(h);
    AVFilterLink *out = vam_filter(h)->outputs[0];
    char layout[64];
    av_channel_layout_describe(&out->ch_layout, layout, sizeof(layout));
    av_log(vam_filter(h), AV_LOG_VERBOSE, "inputs:%d fmt:%s srate:%d cl:%s\n", s->nb_inputs,
           av_get_sample_fmt_name(out->format), out->sample_rate, layout);
    return true;
}

bool vam_has_fifos(uint64_t h, uint64_t *yes)
{
    *yes = vam_mix(h)->fifos != NULL;
    return true;
}

bool vam_free_fifo(uint64_t h, uint64_t i)
{
    av_audio_fifo_free(vam_mix(h)->fifos[i]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    MixContext *s = ctx->priv;
    uint64_t code;
    return vive_amix_activate((uintptr_t)ctx, s->nb_inputs, s->duration_mode, AVERROR_EOF, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}

static int config_output(AVFilterLink *out)
{
    MixContext *s = out->src->priv;
    uint64_t code;
    return vive_amix_config((uintptr_t)out->src, s->nb_inputs, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold int init(AVFilterContext *ctx)
{
    MixContext *s = ctx->priv;
    uint64_t code;
    return vive_amix_init((uintptr_t)ctx, s->nb_inputs, AVERROR(ENOMEM), (uint8_t *)&s->weight_sum,
                          sizeof(s->weight_sum), AV_HAVE_BIGENDIAN, &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    MixContext *s = ctx->priv;
    vive_amix_release_fifos((uintptr_t)ctx, s->nb_inputs);
    av_freep(&s->fifos);
    vive_amix_clear_time((uintptr_t)ctx);
    av_freep(&s->frame_list);
    av_freep(&s->input_state);
    av_freep(&s->input_scale);
    av_freep(&s->scale_norm);
    av_freep(&s->weights);
    av_freep(&s->fdsp);
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    MixContext *s = ctx->priv;
    int status = ff_filter_process_command(ctx, cmd, args, res, res_len, flags);
    if (status < 0)
        return status;
    return vive_amix_command((uintptr_t)ctx, s->nb_inputs, (uint8_t *)&s->weight_sum,
                             sizeof(s->weight_sum), AV_HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}
