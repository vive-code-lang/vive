/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_adapter.h"
#include "video_adapter.h"
#include "report_adapter.h"

static int config_audio_output(AVFilterLink *out);

bool veu_log_level(uint64_t raw,uint64_t level) { veu_state(raw)->loglevel=level; return true; }
bool veu_log_scale(uint64_t raw)
{
    av_log(veu_ctx(raw),AV_LOG_VERBOSE,"EBU +%d scale\n",veu_state(raw)->meter);
    return true;
}
bool veu_no_resampler(uint64_t raw)
{
    av_log(veu_ctx(raw),AV_LOG_ERROR,"True-peak mode requires libswresample to be performed\n");
    return true;
}
bool veu_add_pad(uint64_t raw,uint64_t video,uint64_t index,uint64_t *status)
{
    AVFilterPad pad={ .name=index ? "out1" : "out0", .type=video ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO,
                      .config_props=video ? config_video_output : config_audio_output };
    *status=ff_append_outpad(veu_ctx(raw),&pad);
    return true;
}
typedef struct {
    AVFilterFormatsConfig **in,**out;
} VEUFormats;
bool veu_pixel_format(uint64_t key,uint64_t index,uint64_t *status)
{
    static const enum AVPixelFormat formats[]={ AV_PIX_FMT_RGB24,AV_PIX_FMT_NONE };
    VEUFormats *j=(VEUFormats *)(uintptr_t)key;
    *status=ff_formats_ref(ff_make_pixel_format_list(formats),&j->out[index]->formats);
    return true;
}
bool veu_audio_formats(uint64_t key,uint64_t index,uint64_t *status)
{
    static const enum AVSampleFormat formats[]={ AV_SAMPLE_FMT_DBL,AV_SAMPLE_FMT_NONE };
    VEUFormats *j=(VEUFormats *)(uintptr_t)key;
    AVFilterFormats *list=ff_make_sample_format_list(formats);
    int rc=ff_formats_ref(list,&j->in[0]->formats);
    *status=rc < 0 ? rc : ff_formats_ref(list,&j->out[index]->formats);
    return true;
}
bool veu_backward(uint64_t raw,uint64_t output,uint64_t *status)
{
    *status=ff_outlink_get_status(veu_ctx(raw)->outputs[output]);
    return true;
}
bool veu_stop(uint64_t raw,uint64_t status) { ff_inlink_set_status(veu_ctx(raw)->inputs[0],status); return true; }
bool veu_current(uint64_t raw,uint64_t *frame) { *frame=(uintptr_t)veu_state(raw)->insamples; return true; }
bool veu_consume(uint64_t raw,uint64_t block,uint64_t *frame,uint64_t *status)
{
    AVFilterLink *in=veu_ctx(raw)->inputs[0];
    AVFrame *f=NULL;
    *status=block ? ff_inlink_consume_samples(in,block,block,&f) : ff_inlink_consume_frame(in,&f);
    veu_state(raw)->insamples=f;
    *frame=(uintptr_t)f;
    return true;
}
bool veu_timestamp(uint64_t raw,uint64_t frame,uint64_t index,uint64_t rate,uint64_t *pts)
{
    AVFilterLink *audio=veu_ctx(raw)->outputs[veu_state(raw)->do_video];
    *pts=veu_frame(frame)->pts+av_rescale_q(index,(AVRational){1,rate},audio->time_base);
    return true;
}
bool veu_frame_samples(uint64_t frame,uint64_t *count)
{
    *count = veu_frame(frame)->nb_samples;
    return true;
}
bool veu_writable(uint64_t raw,uint64_t *status)
{
    *status=ff_inlink_make_frame_writable(veu_ctx(raw)->outputs[0],&veu_state(raw)->outpicref);
    return true;
}
bool veu_paint(uint64_t raw)
{
    EBUR128Context *s=veu_state(raw);
    return ebu_video_paint(veu_ctx(raw)->outputs[0],AV_RL64(s->meter_state+80),AV_RL64(s->meter_state+88),
                           av_double2int(s->integrated_loudness),av_double2int(s->loudness_range)) >= 0;
}
bool veu_video_frame(uint64_t raw,uint64_t pts,uint64_t *frame)
{
    AVFilterContext *ctx=veu_ctx(raw);
    AVFrame *pic=veu_state(raw)->outpicref;
    pic->pts=av_rescale_q((int64_t)pts,ctx->inputs[0]->time_base,ctx->outputs[0]->time_base);
    pic->duration=1;
    *frame=(uintptr_t)av_frame_clone(pic);
    return *frame!=0;
}
bool veu_ready(uint64_t raw,uint64_t priority) { ff_filter_set_ready(veu_ctx(raw),priority); return true; }
bool veu_forget(uint64_t raw) { veu_state(raw)->insamples=NULL; return true; }
bool veu_discard(uint64_t raw) { av_frame_free(&veu_state(raw)->insamples); return true; }
bool veu_submit(uint64_t raw,uint64_t idx,uint64_t frame,uint64_t *status)
{
    *status=ff_filter_frame(veu_ctx(raw)->outputs[idx],veu_frame(frame));
    return true;
}
bool veu_acknowledge(uint64_t raw, uint64_t *present, uint64_t *code, uint64_t *clock)
{
    int status = 0;
    int64_t pts = AV_NOPTS_VALUE;
    *present = ff_inlink_acknowledge_status(veu_ctx(raw)->inputs[0], &status, &pts);
    *code = status;
    *clock = pts;
    return true;
}
bool veu_send_status(uint64_t raw, uint64_t output, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(veu_ctx(raw)->outputs[output], status, pts);
    return true;
}
bool veu_wanted(uint64_t raw,uint64_t output,uint64_t *yes)
{
    *yes=ff_outlink_frame_wanted(veu_ctx(raw)->outputs[output]);
    return true;
}
bool veu_request(uint64_t raw) { ff_inlink_request_frame(veu_ctx(raw)->inputs[0]); return true; }
bool veu_dispose(uint64_t raw)
{
    EBUR128Context *s=veu_state(raw);
    av_freep(&s->meter_rows);
    av_freep(&s->meter_state);
    av_freep(&s->hist400);
    av_freep(&s->hist3000);
    av_freep(&s->filter_state);
    av_freep(&s->ch_weighting);
    av_freep(&s->cache400);
    av_freep(&s->cache3000);
    av_freep(&s->sum400);
    av_freep(&s->sum3000);
    av_freep(&s->true_peaks);
    av_freep(&s->sample_peaks);
    av_freep(&s->true_peaks_per_frame);
    av_frame_free(&s->insamples);
    av_frame_free(&s->outpicref);
#if CONFIG_SWRESAMPLE
    av_freep(&s->swr_buf);
    swr_free(&s->swr_ctx);
#endif
    return true;
}
static av_cold int init(AVFilterContext *ctx)
{
    EBUR128Context *s=ctx->priv;
    uint64_t code;
    return vive_ebu_init((uintptr_t)ctx,s->do_video,s->metadata,s->peak_mode,CONFIG_SWRESAMPLE,
                         s->loglevel,AV_LOG_QUIET,AV_LOG_INFO,AV_LOG_VERBOSE,AVERROR(EINVAL),AVERROR(ENOMEM),&code)
           ? (int)code : AVERROR_BUG;
}
static int config_audio_input(AVFilterLink *in)
{
    AVFilterContext *ctx=in->dst;
    EBUR128Context *s=ctx->priv;
    return vive_ebu_input((uintptr_t)ctx,in->sample_rate,s->metadata,s->peak_mode) ? 0 : AVERROR_BUG;
}
static int config_audio_output(AVFilterLink *out)
{
    static const uint64_t rear=AV_CH_BACK_LEFT|AV_CH_BACK_CENTER|AV_CH_BACK_RIGHT|AV_CH_TOP_BACK_LEFT|
        AV_CH_TOP_BACK_CENTER|AV_CH_TOP_BACK_RIGHT|AV_CH_SIDE_LEFT|AV_CH_SIDE_RIGHT|
        AV_CH_SURROUND_DIRECT_LEFT|AV_CH_SURROUND_DIRECT_RIGHT;
    AVFilterContext *ctx=out->src;
    EBUR128Context *s=ctx->priv;
    uint64_t code;
    return vive_ebu_output((uintptr_t)ctx,out->ch_layout.nb_channels,out->sample_rate,s->peak_mode,
                           AV_CHAN_LOW_FREQUENCY,AV_CHAN_LOW_FREQUENCY_2,rear,AVERROR(ENOMEM),&code)
           ? (int)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    EBUR128Context *s=ctx->priv;
    uint64_t code;
    return vive_ebu_activate((uintptr_t)ctx,s->stream,sizeof(s->stream),ctx->inputs[0]->sample_rate,
                             s->nb_samples,s->peak_mode,s->do_video,AVERROR(ENOMEM),&code)
           ? (int)code : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx,AVFilterFormatsConfig **in,AVFilterFormatsConfig **out)
{
    const EBUR128Context *s=ctx->priv;
    VEUFormats formats={in,out};
    uint64_t code;
    return vive_ebu_formats((uintptr_t)&formats,s->do_video,&code) ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    EBUR128Context *s=ctx->priv;
    vive_ebu_finish((uintptr_t)ctx,s->nb_channels);
}
