/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg adaptive filters, Copyright (c) 2019, 2023 Paul B Mahol.
 * Paired audio-frame interface for FFmpeg filters with per-channel state. */
#include <stdatomic.h>

bool FFV_FRAME_FN(downstream)(uint64_t, uint64_t *);
bool FFV_FRAME_FN(stop)(uint64_t, uint64_t, uint64_t);
bool FFV_FRAME_FN(state)(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool FFV_FRAME_FN(ack)(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool FFV_FRAME_FN(publish)(uint64_t, uint64_t, uint64_t);
bool FFV_FRAME_FN(wanted)(uint64_t, uint64_t *);
bool FFV_FRAME_FN(request)(uint64_t, uint64_t);
bool FFV_FRAME_FN(available)(uint64_t, uint64_t, uint64_t, uint64_t *);
bool FFV_FRAME_FN(consume)(uint64_t, uint64_t, uint64_t, uint64_t *);
bool FFV_FRAME_FN(allocate_output)(uint64_t);
bool FFV_FRAME_FN(job_shape)(uint64_t, uint64_t *, uint64_t *);
bool FFV_FRAME_FN(execute)(uint64_t, uint64_t);
bool FFV_FRAME_FN(channel)(uint64_t, uint64_t);
bool FFV_FRAME_FN(stamp)(uint64_t);
bool FFV_FRAME_FN(release_input)(uint64_t, uint64_t);
bool FFV_FRAME_FN(release_output)(uint64_t);
bool FFV_FRAME_FN(deliver)(uint64_t, uint64_t *);

typedef struct {
    AVFilterContext *ctx;
    AVFrame *out;
    atomic_bool rejected;
} FFVivePairRun;

static FFVivePairRun *ffv_pair_run(uint64_t h) { return (FFVivePairRun *)(uintptr_t)h; }
static FFV_FRAME_CONTEXT *ffv_pair_context(uint64_t h) { return ffv_pair_run(h)->ctx->priv; }
static AVFilterLink *ffv_pair_in(uint64_t h, uint64_t index) { return ffv_pair_run(h)->ctx->inputs[index]; }
static AVFilterLink *ffv_pair_out(uint64_t h) { return ffv_pair_run(h)->ctx->outputs[0]; }

bool FFV_FRAME_FN(downstream)(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(ffv_pair_out(h));
    return true;
}

bool FFV_FRAME_FN(stop)(uint64_t h, uint64_t index, uint64_t code)
{
    ff_inlink_set_status(ffv_pair_in(h, index), (int)(int64_t)code);
    return true;
}

bool FFV_FRAME_FN(state)(uint64_t h, uint64_t index, uint64_t *queued, uint64_t *held)
{
    *queued = ff_inlink_queued_samples(ffv_pair_in(h, index));
    *held = ffv_pair_context(h)->frame[index] != NULL;
    return true;
}

bool FFV_FRAME_FN(ack)(uint64_t h, uint64_t index, uint64_t *code, uint64_t *stamp)
{
    int status;
    int64_t pts;
    if (!ff_inlink_acknowledge_status(ffv_pair_in(h, index), &status, &pts))
        return false;
    *code = status;
    *stamp = pts;
    return true;
}

bool FFV_FRAME_FN(publish)(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(ffv_pair_out(h), (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool FFV_FRAME_FN(wanted)(uint64_t h, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(ffv_pair_out(h));
    return true;
}

bool FFV_FRAME_FN(request)(uint64_t h, uint64_t index)
{
    ff_inlink_request_frame(ffv_pair_in(h, index));
    return true;
}

bool FFV_FRAME_FN(available)(uint64_t h, uint64_t index, uint64_t count, uint64_t *yes)
{
    *yes = ff_inlink_check_available_samples(ffv_pair_in(h, index), count) > 0;
    return true;
}

bool FFV_FRAME_FN(consume)(uint64_t h, uint64_t index, uint64_t count, uint64_t *code)
{
    *code = ff_inlink_consume_samples(ffv_pair_in(h, index), count, count, &ffv_pair_context(h)->frame[index]);
    return true;
}

bool FFV_FRAME_FN(allocate_output)(uint64_t h)
{
    FFVivePairRun *run = ffv_pair_run(h);
    run->out = ff_get_audio_buffer(ffv_pair_out(h), ffv_pair_context(h)->frame[0]->nb_samples);
    return run->out != NULL;
}

bool FFV_FRAME_FN(job_shape)(uint64_t h, uint64_t *channels, uint64_t *threads)
{
    *channels = ffv_pair_out(h)->ch_layout.nb_channels;
    *threads = ff_filter_get_nb_threads(ffv_pair_run(h)->ctx);
    return true;
}

static int ffv_pair_channels(AVFilterContext *ctx, void *arg, int job, int jobs)
{
    FFVivePairRun *run = arg;
    if (!FFV_FRAME_ENTRY(slice)((uintptr_t)run, job, jobs, run->out->ch_layout.nb_channels)) {
        atomic_store_explicit(&run->rejected, true, memory_order_relaxed);
        return AVERROR_BUG;
    }
    return 0;
}

bool FFV_FRAME_FN(execute)(uint64_t h, uint64_t jobs)
{
    FFVivePairRun *run = ffv_pair_run(h);
    int status = ff_filter_execute(run->ctx, ffv_pair_channels, run, NULL, jobs);
    return status >= 0 && !atomic_load_explicit(&run->rejected, memory_order_relaxed);
}

bool FFV_FRAME_FN(stamp)(uint64_t h)
{
    AVFrame *out = ffv_pair_run(h)->out, *input = ffv_pair_context(h)->frame[0];
    out->pts = input->pts;
    out->duration = input->duration;
    return true;
}

bool FFV_FRAME_FN(release_input)(uint64_t h, uint64_t index)
{
    av_frame_free(&ffv_pair_context(h)->frame[index]);
    return true;
}

bool FFV_FRAME_FN(release_output)(uint64_t h)
{
    av_frame_free(&ffv_pair_run(h)->out);
    return true;
}

bool FFV_FRAME_FN(deliver)(uint64_t h, uint64_t *code)
{
    AVFrame *out = ffv_pair_run(h)->out;
    ffv_pair_run(h)->out = NULL;
    *code = ff_filter_frame(ffv_pair_out(h), out);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **inputs,
                         AVFilterFormatsConfig **outputs)
{
    const FFV_FRAME_CONTEXT *s = ctx->priv;
    uint64_t a, b;
    if (!FFV_FRAME_ENTRY(formats)(s->precision, AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE, &a, &b))
        return AVERROR_BUG;
    const enum AVSampleFormat formats[] = { (int)(int64_t)a, (int)(int64_t)b, AV_SAMPLE_FMT_NONE };
    return ff_set_sample_formats_from_list2(ctx, inputs, outputs, formats);
}

static int activate(AVFilterContext *ctx)
{
    FFVivePairRun run = { .ctx = ctx };
    uint64_t code;
    return FFV_FRAME_ENTRY(activate)((uintptr_t)&run, AVERROR(ENOMEM), AVERROR_BUG, &code)
        ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    FFVivePairRun run = { .ctx = ctx };
    FFV_FRAME_ENTRY(close)((uintptr_t)&run);
}

#undef FFV_FRAME_CONTEXT
#undef FFV_FRAME_FN
#undef FFV_FRAME_ENTRY
