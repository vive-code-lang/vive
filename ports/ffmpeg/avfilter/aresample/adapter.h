/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "aresample.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vars_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AResampleContext *vars_state(uint64_t raw) { return vars_ctx(raw)->priv; }
static AVFrame *vars_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vars_alloc(uint64_t raw)
{
    return (vars_state(raw)->swr = swr_alloc()) != NULL;
}
bool vars_dispose(uint64_t raw)
{
    swr_free(&vars_state(raw)->swr);
    return true;
}
bool vars_rate(uint64_t raw, uint64_t value)
{
    av_opt_set_int(vars_state(raw)->swr, "osr", value, 0);
    return true;
}
bool vars_options(uint64_t raw, uint64_t *hz, uint64_t *format)
{
    enum AVSampleFormat value;
    int64_t rate;
    av_opt_get_sample_fmt(vars_state(raw)->swr, "osf", 0, &value);
    av_opt_get_int(vars_state(raw)->swr, "osr", 0, &rate);
    *hz = rate;
    *format = (int)value;
    return true;
}
typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig *side[2];
    AVChannelLayout pending;
} VArsFormats;

bool vars_formats(uint64_t key, uint64_t which, uint64_t rates, uint64_t fixed, uint64_t value,
                  uint64_t *status)
{
    VArsFormats *job = (VArsFormats *)(uintptr_t)key;
    AVFilterFormats *list;
    if (rates) {
        const int values[] = { value, -1 };
        list = fixed ? ff_make_format_list(values) : ff_all_samplerates();
        *status = ff_formats_ref(list, &job->side[which]->samplerates);
    } else {
        const enum AVSampleFormat values[] = { value, AV_SAMPLE_FMT_NONE };
        list = fixed ? ff_make_sample_format_list(values) : ff_all_formats(AVMEDIA_TYPE_AUDIO);
        *status = ff_formats_ref(list, &job->side[which]->formats);
    }
    return true;
}
bool vars_layout_option(uint64_t key, uint64_t *valid)
{
    VArsFormats *job = (VArsFormats *)(uintptr_t)key;
    AResampleContext *s = job->ctx->priv;
    av_opt_get_chlayout(s->swr, "ochl", 0, &job->pending);
    *valid = av_channel_layout_check(&job->pending);
    return true;
}
bool vars_layout(uint64_t key, uint64_t which, uint64_t fixed, uint64_t *status)
{
    VArsFormats *job = (VArsFormats *)(uintptr_t)key;
    const AVChannelLayout values[] = { job->pending, { 0 } };
    AVFilterChannelLayouts *layouts = fixed ? ff_make_channel_layout_list(values) : ff_all_channel_counts();
    *status = ff_channel_layouts_ref(layouts, &job->side[which]->channel_layouts);
    return true;
}
bool vars_connect(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vars_ctx(raw);
    const AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
    *status = swr_alloc_set_opts2(&vars_state(raw)->swr, &out->ch_layout, out->format, out->sample_rate,
                                  &in->ch_layout, in->format, in->sample_rate, 0, ctx);
    return true;
}
bool vars_downmix(uint64_t raw, uint64_t *present, uint64_t *kind, uint64_t *center, uint64_t *surround,
                  uint64_t *center_ltrt, uint64_t *surround_ltrt, uint64_t *lfe)
{
    AVFilterLink *in = vars_ctx(raw)->inputs[0];
    const AVFrameSideData *sd = av_frame_side_data_get(in->side_data, in->nb_side_data, AV_FRAME_DATA_DOWNMIX_INFO);
    const AVDownmixInfo empty = {0};
    const AVDownmixInfo *di = sd ? (const AVDownmixInfo *)sd->data : &empty;
    *present = sd != NULL;
    *kind = di->preferred_downmix_type;
    *center = av_double2int(di->center_mix_level);
    *surround = av_double2int(di->surround_mix_level);
    *center_ltrt = av_double2int(di->center_mix_level_ltrt);
    *surround_ltrt = av_double2int(di->surround_mix_level_ltrt);
    *lfe = av_double2int(di->lfe_mix_level);
    return true;
}
bool vars_mix(uint64_t raw, uint64_t center, uint64_t surround, uint64_t lfe, uint64_t matrix)
{
    AVFilterContext *ctx = vars_ctx(raw);
    SwrContext *swr = vars_state(raw)->swr;
    av_log(ctx, AV_LOG_VERBOSE, "Mix levels: center %f - surround %f - lfe %f.\n",
           av_int2double(center), av_int2double(surround), av_int2double(lfe));
    av_opt_set_double(swr, "clev", av_int2double(center), 0);
    av_opt_set_double(swr, "slev", av_int2double(surround), 0);
    av_opt_set_double(swr, "lfe_mix_level", av_int2double(lfe), 0);
    av_opt_set_int(swr, "matrix_encoding", matrix, 0);
    return true;
}
bool vars_remove_link_downmix(uint64_t raw)
{
    AVFilterLink *out = vars_ctx(raw)->outputs[0];
    av_frame_side_data_remove(&out->side_data, &out->nb_side_data, AV_FRAME_DATA_DOWNMIX_INFO);
    return true;
}
bool vars_swr_init(uint64_t raw, uint64_t *status)
{
    *status = swr_init(vars_state(raw)->swr);
    return true;
}
bool vars_publish_config(uint64_t raw)
{
    AVFilterContext *ctx = vars_ctx(raw);
    AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
    SwrContext *swr = vars_state(raw)->swr;
    int64_t rate;
    enum AVSampleFormat fmt;
    AVChannelLayout layout = {0};
    char before[128], after[128];
    av_opt_get_int(swr, "osr", 0, &rate);
    av_opt_get_chlayout(swr, "ochl", 0, &layout);
    av_opt_get_sample_fmt(swr, "osf", 0, &fmt);
    out->time_base = (AVRational){ 1, rate };
    av_assert0(out->sample_rate == rate);
    av_assert0(!av_channel_layout_compare(&out->ch_layout, &layout));
    av_assert0(out->format == fmt);
    av_channel_layout_uninit(&layout);
    av_channel_layout_describe(&in->ch_layout, before, sizeof(before));
    av_channel_layout_describe(&out->ch_layout, after, sizeof(after));
    av_log(ctx, AV_LOG_VERBOSE, "ch:%d chl:%s fmt:%s r:%dHz -> ch:%d chl:%s fmt:%s r:%dHz\n",
           in->ch_layout.nb_channels, before, av_get_sample_fmt_name(in->format), in->sample_rate,
           out->ch_layout.nb_channels, after, av_get_sample_fmt_name(out->format), out->sample_rate);
    return true;
}
bool vars_downstream(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vars_ctx(raw)->outputs[0]);
    return true;
}
bool vars_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vars_ctx(raw)->inputs[0],status); return true; }
bool vars_consume(uint64_t raw, uint64_t *frame, uint64_t *status)
{
    AVFrame *input = NULL;
    *status = ff_inlink_consume_frame(vars_ctx(raw)->inputs[0], &input);
    *frame = (uintptr_t)input;
    return true;
}
bool vars_info(uint64_t frame, uint64_t *count, uint64_t *pts)
{
    AVFrame *f = vars_frame(frame);
    *count = f->nb_samples;
    *pts = f->pts;
    return true;
}
bool vars_buffer(uint64_t raw, uint64_t n, uint64_t *frame)
{
    *frame = (uintptr_t)ff_get_audio_buffer(vars_ctx(raw)->outputs[0], n);
    return *frame != 0;
}
bool vars_properties(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vars_frame(output),vars_frame(input));
    return true;
}
bool vars_output_layout(uint64_t raw, uint64_t output, uint64_t *status)
{
    AVFrame *f = vars_frame(output);
    AVFilterLink *out = vars_ctx(raw)->outputs[0];
    f->format = out->format;
    *status = av_channel_layout_copy(&f->ch_layout, &out->ch_layout);
    f->sample_rate = out->sample_rate;
    return true;
}
bool vars_different(uint64_t input, uint64_t output, uint64_t *changed)
{
    *changed = av_channel_layout_compare(&vars_frame(output)->ch_layout,&vars_frame(input)->ch_layout) != 0;
    return true;
}
bool vars_clean_layout(uint64_t raw)
{
    AVFrame *f = vars_frame(raw);
    av_frame_side_data_remove_by_props(&f->side_data,&f->nb_side_data,AV_SIDE_DATA_PROP_CHANNEL_DEPENDENT);
    return true;
}
bool vars_set_pts(uint64_t raw, uint64_t pts) { vars_frame(raw)->pts = pts; return true; }
bool vars_delay(uint64_t raw, uint64_t hz, uint64_t *n) { *n = swr_get_delay(vars_state(raw)->swr,hz); return true; }
bool vars_next_pts(uint64_t raw, uint64_t in, uint64_t *pts) { *pts = swr_next_pts(vars_state(raw)->swr,in); return true; }
bool vars_convert(uint64_t raw, uint64_t out, uint64_t capacity, uint64_t in, uint64_t count, uint64_t *n)
{
    const uint8_t *const *input = in ? (const uint8_t *const *)vars_frame(in)->extended_data : NULL;
    *n = swr_convert(vars_state(raw)->swr,vars_frame(out)->extended_data,capacity,input,count);
    return true;
}
bool vars_resize(uint64_t raw, uint64_t output, uint64_t n)
{
    AVFrame *f = vars_frame(output);
    f->sample_rate = vars_ctx(raw)->outputs[0]->sample_rate;
    f->nb_samples = n;
    return true;
}
bool vars_release(uint64_t raw) { AVFrame *f = vars_frame(raw); av_frame_free(&f); return true; }
bool vars_submit(uint64_t raw, uint64_t f, uint64_t *status)
{
    *status = ff_filter_frame(vars_ctx(raw)->outputs[0],vars_frame(f));
    return true;
}
bool vars_ack(uint64_t raw, uint64_t *present, uint64_t *status)
{
    int code = 0;
    int64_t pts;
    *present = ff_inlink_acknowledge_status(vars_ctx(raw)->inputs[0],&code,&pts);
    *status = code;
    return true;
}
bool vars_finish(uint64_t raw, uint64_t status, uint64_t pts)
{ ff_outlink_set_status(vars_ctx(raw)->outputs[0],status,pts); return true; }
bool vars_wanted(uint64_t raw, uint64_t *yes)
{ *yes = ff_outlink_frame_wanted(vars_ctx(raw)->outputs[0]); return true; }
bool vars_request(uint64_t raw) { ff_inlink_request_frame(vars_ctx(raw)->inputs[0]); return true; }

static av_cold int preinit(AVFilterContext *ctx)
{
    AResampleContext *s = ctx->priv;
    uint64_t code;
    return vive_ars_open((uintptr_t)ctx,s->state,sizeof(s->state),AV_NOPTS_VALUE,AVERROR(ENOMEM),&code)
        ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_ars_close((uintptr_t)ctx); }
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    AResampleContext *s = ctx->priv;
    VArsFormats job = { .ctx = ctx, .side = {in[0],out[0]} };
    uint64_t code;
    bool ok = vive_ars_formats((uintptr_t)ctx,(uintptr_t)&job,s->sample_rate_arg,AV_SAMPLE_FMT_NONE,&code);
    av_channel_layout_uninit(&job.pending);
    return ok ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    AResampleContext *s = ctx->priv;
    uint64_t code;
    return vive_ars_config((uintptr_t)ctx,s->state,sizeof(s->state),ctx->inputs[0]->sample_rate,out->sample_rate,
                           AV_DOWNMIX_TYPE_LTRT,AV_DOWNMIX_TYPE_DPLII,AV_MATRIX_ENCODING_NONE,
                           AV_MATRIX_ENCODING_DOLBY,AV_MATRIX_ENCODING_DPLII,&code) ? (int)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AResampleContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t code;
    return vive_ars_activate((uintptr_t)ctx,s->state,sizeof(s->state),in->sample_rate,ctx->outputs[0]->sample_rate,
                             in->time_base.num,in->time_base.den,AV_NOPTS_VALUE,AVERROR(ENOMEM),FFERROR_NOT_READY,&code)
        ? (int)code : AVERROR_BUG;
}
