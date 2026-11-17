/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "dynaudnorm.h"

bool vdyn_llrint(uint64_t bits, uint64_t *result)
{
    *result = (uint64_t)llrint(av_int2double(bits));
    return true;
}

static AVFilterContext *vdyn_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static DynamicAudioNormalizerContext *vdyn_state(uint64_t raw) { return vdyn_ctx(raw)->priv; }
static AVFrame *vdyn_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

static void vdyn_options(const DynamicAudioNormalizerContext *s, uint8_t *opts)
{
    const double numeric[] = { s->peak_value, s->target_rms, s->max_amplification,
                               s->compress_factor, s->threshold };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(numeric); ++i)
        AV_WL64(opts + i * 8, av_double2int(numeric[i]));
    AV_WL64(opts + 40, s->filter_size);
    AV_WL64(opts + 48, s->alt_boundary_mode);
    AV_WL64(opts + 56, s->channels_coupled);
    AV_WL64(opts + 64, s->dc_correction);
    AV_WL64(opts + 72, s->expr_str != NULL);
}

typedef struct {
    AVFilterContext *ctx;
    AVFrame *input, *output, *analyzed;
    int64_t sample_count;
    uint8_t options[80];
    int emitting, enabled;
} VDynJob;

static VDynJob *vdyn_job(uint64_t key) { return (VDynJob *)(uintptr_t)key; }
static DynamicAudioNormalizerContext *vdyn_job_state(uint64_t key) { return vdyn_job(key)->ctx->priv; }

bool vdyn_bypass(uint64_t key, uint64_t ch, uint64_t *bypass)
{
    VDynJob *job = vdyn_job(key);
    AVFrame *frame = job->emitting ? job->output : job->input;
    enum AVChannel channel = av_channel_layout_channel_from_index(&frame->ch_layout, ch);
    *bypass = av_channel_layout_index_from_channel(&vdyn_job_state(key)->ch_layout, channel) < 0;
    return true;
}
bool vdyn_measure(uint64_t key, uint64_t ch, uint64_t mask, uint64_t peak, uint64_t energy,
                  uint64_t *next_peak, uint64_t *next_energy)
{
    AVFrame *f = vdyn_job(key)->analyzed;
    return vive_dyna_measure(f->extended_data[ch], f->nb_samples * sizeof(double), mask, peak, energy,
                             HAVE_BIGENDIAN, next_peak, next_energy);
}
bool vdyn_dc(uint64_t key, uint64_t ch, uint64_t old, uint64_t first, uint64_t bypass, uint64_t *next)
{
    AVFrame *f = vdyn_job(key)->input;
    return vive_dyna_dc(f->extended_data[ch], f->nb_samples * sizeof(double), old, first, bypass, HAVE_BIGENDIAN, next);
}
bool vdyn_compress(uint64_t key, uint64_t ch, uint64_t previous, uint64_t next)
{
    AVFrame *f = vdyn_job(key)->input;
    return vive_dyna_compress(f->extended_data[ch], f->nb_samples * sizeof(double), previous, next, HAVE_BIGENDIAN);
}
bool vdyn_slide(uint64_t key, uint64_t ch, uint64_t length, uint64_t advance)
{
    AVFrame *in = vdyn_job(key)->input, *win = vdyn_job_state(key)->window;
    return vive_dyna_window(in->extended_data[ch], in->nb_samples * sizeof(double),
                            win->extended_data[ch], win->nb_samples * sizeof(double), length, advance);
}
bool vdyn_select_window(uint64_t key, uint64_t use, uint64_t *count)
{
    VDynJob *job = vdyn_job(key);
    job->analyzed = use ? vdyn_job_state(key)->window : job->input;
    *count = job->analyzed->nb_samples;
    return true;
}
bool vdyn_evaluate(uint64_t key, uint64_t ch, uint64_t counter, uint64_t channels, uint64_t time,
                   uint64_t rate, uint64_t peak, uint64_t *result)
{
    DynamicAudioNormalizerContext *s = vdyn_job_state(key);
    const double values[VAR_VARS_NB] = {
        [VAR_CH] = av_int2double(ch), [VAR_SN] = av_int2double(counter),
        [VAR_NB_CHANNELS] = av_int2double(channels), [VAR_T] = av_int2double(time),
        [VAR_SR] = av_int2double(rate), [VAR_P] = av_int2double(peak),
    };
    *result = av_double2int(av_expr_eval(s->expr, values, s));
    return true;
}
bool vdyn_update_channel(uint64_t key, uint64_t ch)
{
    VDynJob *job = vdyn_job(key);
    DynamicAudioNormalizerContext *s = vdyn_job_state(key);
    return vive_dyna_update_one(key, s->history + ch * s->span, s->span,
        s->weights, sizeof(s->weights), job->options, sizeof(job->options),
        ch, job->analyzed->nb_samples, s->channels, job->sample_count, job->ctx->outputs[0]->sample_rate);
}
bool vdyn_amplify(uint64_t key, uint64_t ch, uint64_t previous, uint64_t next)
{
    VDynJob *job = vdyn_job(key);
    uint8_t *src = job->input->extended_data[ch], *dst = job->output->extended_data[ch];
    size_t bytes = job->output->nb_samples * sizeof(double);
    return vive_dyna_amplify(src == dst ? NULL : src, src == dst ? 0 : bytes, dst, bytes,
                             previous, next, HAVE_BIGENDIAN);
}
bool vdyn_amplify_channel(uint64_t key, uint64_t ch)
{
    VDynJob *job = vdyn_job(key);
    DynamicAudioNormalizerContext *s = vdyn_job_state(key);
    return vive_dyna_emit_one(key, s->history + ch * s->span, s->span, ch, job->enabled);
}
static int vdyn_worker(AVFilterContext *ctx, void *data, int number, int jobs)
{
    VDynJob *job = data;
    DynamicAudioNormalizerContext *s = ctx->priv;
    return vive_dyna_slice((uintptr_t)job, job->emitting, s->channels, number, jobs) ? 0 : AVERROR_BUG;
}
bool vdyn_parallel_analysis(uint64_t key, uint64_t jobs)
{
    VDynJob *job = vdyn_job(key);
    return ff_filter_execute(job->ctx, vdyn_worker, job, NULL, jobs) >= 0;
}
bool vdyn_execute_emit(uint64_t raw, uint64_t input, uint64_t output, uint64_t enabled, uint64_t workers)
{
    VDynJob job = { .ctx = vdyn_ctx(raw), .input = vdyn_frame(input), .output = vdyn_frame(output),
                    .emitting = 1, .enabled = enabled };
    return ff_filter_execute(job.ctx, vdyn_worker, &job, NULL, workers) >= 0;
}
bool vdyn_analyze_frame(uint64_t raw, uint64_t frame, uint64_t length, uint64_t advance)
{
    AVFilterContext *ctx = vdyn_ctx(raw);
    DynamicAudioNormalizerContext *s = ctx->priv;
    AVFrame *in = vdyn_frame(frame);
    VDynJob job = { .ctx = ctx, .input = in, .analyzed = in,
                    .sample_count = ff_filter_link(ctx->outputs[0])->sample_count_in };
    vdyn_options(s, job.options);
    return vive_dyna_analysis((uintptr_t)&job, s->history, s->channels * s->span,
        s->weights, sizeof(s->weights), job.options, sizeof(job.options),
        in->nb_samples, s->channels, length, advance, job.sample_count,
        ctx->outputs[0]->sample_rate, ff_filter_get_nb_threads(ctx));
}
bool vdyn_pad(uint64_t raw, uint64_t frame, uint64_t ch, uint64_t alternate, uint64_t dc,
              uint64_t bias, uint64_t peak, uint64_t rms)
{
    AVFrame *out = vdyn_frame(frame);
    return vive_dyna_pad(out->extended_data[ch], out->nb_samples * sizeof(double),
                         alternate, dc, bias, peak, rms, HAVE_BIGENDIAN);
}
