/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg libswresample/soxr_resample.c, Rob Sykes, 2012. */
#include "swr_soxr_vive.h"
#include "libavutil/intfloat.h"

typedef struct SwrSoxrOptions {
    soxr_io_spec_t io;
    soxr_quality_spec_t quality;
    soxr_error_t error;
} SwrSoxrOptions;

typedef struct SwrSoxrQueue {
    SwrContext *s;
    uint8_t *planes[SWR_CH_MAX];
} SwrSoxrQueue;

static SwrSoxrOptions *sx_options(uint64_t address) { return (SwrSoxrOptions *)(uintptr_t)address; }
static SwrSoxrQueue *sx_queue(uint64_t address) { return (SwrSoxrQueue *)(uintptr_t)address; }
static soxr_t sx_engine(uint64_t address) { return (soxr_t)(uintptr_t)address; }

bool ff_sx_specs(uint64_t raw, uint64_t sample, uint64_t recipe, uint64_t flags, uint64_t precision)
{
    SwrSoxrOptions *options = sx_options(raw);
    options->io = soxr_io_spec((soxr_datatype_t)sample, (soxr_datatype_t)sample);
    options->quality = soxr_quality_spec((int)recipe, (unsigned long)flags);
    options->quality.precision = av_int2double(precision);
    return true;
}

bool ff_sx_set_band(uint64_t raw, uint64_t cutoff)
{
#ifdef SOXR_VERSION
    sx_options(raw)->quality.passband_end = av_int2double(cutoff);
#else
    sx_options(raw)->quality.bw_pc = av_int2double(cutoff);
#endif
    return true;
}

bool ff_sx_release(uint64_t engine)
{
    soxr_delete(sx_engine(engine));
    return true;
}

bool ff_sx_create(uint64_t raw, uint64_t in_rate, uint64_t out_rate, uint64_t *engine)
{
    SwrSoxrOptions *options = sx_options(raw);
    *engine = (uintptr_t)soxr_create((int)in_rate, (int)out_rate, 0, &options->error,
                                    &options->io, &options->quality, NULL);
    return true;
}

bool ff_sx_error_log(uint64_t raw)
{
    av_log(NULL, AV_LOG_ERROR, "soxr_create: %s\n", sx_options(raw)->error);
    return true;
}

bool ff_sx_channels(uint64_t engine, uint64_t count, uint64_t *error)
{
    *error = (uintptr_t)soxr_set_num_channels(sx_engine(engine), (unsigned)count);
    return true;
}

bool ff_sx_latch(uint64_t engine, uint64_t error, uint64_t *result)
{
    *result = (uintptr_t)soxr_set_error(sx_engine(engine), (soxr_error_t)(uintptr_t)error);
    return true;
}

bool ff_sx_process(uint64_t engine, uint64_t src, uint64_t count, uint64_t dst, uint64_t capacity,
                   uint64_t *error, uint64_t *consumed, uint64_t *produced)
{
    size_t idone = 0, odone = 0;
    *error = (uintptr_t)soxr_process(sx_engine(engine), (soxr_in_t)(uintptr_t)src, count, &idone,
                                     (soxr_out_t)(uintptr_t)dst, capacity, &odone);
    *consumed = idone;
    *produced = odone;
    return true;
}

bool ff_sx_latency(uint64_t engine, uint64_t *bits)
{
    *bits = av_double2int(soxr_delay(sx_engine(engine)));
    return true;
}

bool ff_sx_flush_input(uint64_t engine)
{
    soxr_process(sx_engine(engine), NULL, 0, NULL, NULL, 0, NULL);
    return true;
}

bool ff_sx_drain_zero(uint64_t engine)
{
    float dummy = 0;
    size_t idone, odone;
    soxr_process(sx_engine(engine), &dummy, 0, &idone, &dummy, 0, &odone);
    return true;
}

bool ff_sx_buffered(uint64_t raw, uint64_t *count, uint64_t *planes, uint64_t *index,
                    uint64_t *width, uint64_t *planar)
{
    SwrContext *s = sx_queue(raw)->s;
    *count = s->in_buffer_count;
    *planes = s->in_buffer.ch_count;
    *index = s->in_buffer_index;
    *width = s->in_buffer.bps;
    *planar = s->in_buffer.planar;
    return true;
}

bool ff_sx_bind_plane(uint64_t raw, uint64_t plane, uint64_t source, uint64_t offset)
{
    SwrSoxrQueue *q = sx_queue(raw);
    q->planes[plane] = q->s->in_buffer.ch[source] + offset;
    return true;
}

bool ff_sx_submit_all(uint64_t engine, uint64_t raw, uint64_t count, uint64_t planar, uint64_t *error)
{
    SwrSoxrQueue *q = sx_queue(raw);
    void *data = planar ? (void *)q->planes : q->planes[0];
    *error = (uintptr_t)soxr_process(sx_engine(engine), data, count, NULL, data, 0, NULL);
    return true;
}

bool ff_sx_clear_buffer(uint64_t raw)
{
    SwrContext *s = sx_queue(raw)->s;
    s->in_buffer_count = s->in_buffer_index = 0;
    return true;
}

static struct ResampleContext *create(struct ResampleContext *previous, int out_rate, int in_rate,
        int filter_size, int phase_shift, int linear, double cutoff, enum AVSampleFormat format,
        enum SwrFilterType filter_type, double kaiser_beta, double precision, int cheby, int exact_rational)
{
    SwrSoxrOptions options;
    uint64_t handle;
#ifdef SOXR_VERSION
    int legacy = 0;
#else
    int legacy = 1;
#endif
    return vive_swr_soxr_create((uintptr_t)&options, (uintptr_t)previous, in_rate, out_rate, format,
                                av_double2int(cutoff), av_double2int(precision), cheby,
                                SOXR_HI_PREC_CLOCK | SOXR_ROLLOFF_NONE, legacy, &handle)
         ? (struct ResampleContext *)(uintptr_t)handle : NULL;
}

static void destroy(struct ResampleContext **c)
{
    uint64_t empty;
    if (vive_swr_soxr_destroy((uintptr_t)*c, &empty))
        *c = (struct ResampleContext *)(uintptr_t)empty;
}

static int flush(SwrContext *s)
{
    SwrSoxrQueue pending = { .s = s };
    uint64_t fixup, status;
    if (!vive_swr_soxr_flush((uintptr_t)s->resample, (uintptr_t)&pending, &fixup, &status))
        return AVERROR_BUG;
    s->delayed_samples_fixup = av_int2double(fixup);
    return (int)status;
}

static int process(struct ResampleContext *c, AudioData *dst, int dst_size,
                   AudioData *src, int src_size, int *consumed)
{
    uint64_t code, count;
    if (!vive_swr_soxr_process((uintptr_t)c, src->ch_count, (uintptr_t)src->ch, src_size,
                               (uintptr_t)dst->ch, dst_size, &code, &count))
        return AVERROR_BUG;
    *consumed = (int)count;
    return (int)code;
}

static int64_t get_delay(SwrContext *s, int64_t base)
{
    uint64_t delay;
    return vive_swr_soxr_delay((uintptr_t)s->resample, s->flushed, av_double2int(s->delayed_samples_fixup),
                               s->out_sample_rate, s->in_sample_rate, s->in_buffer_count, base, &delay)
         ? (int64_t)delay : AVERROR_BUG;
}

static int64_t get_out_samples(SwrContext *s, int in_samples)
{
    uint64_t samples;
    return vive_swr_soxr_out_samples((uintptr_t)s->resample, s->flushed, av_double2int(s->delayed_samples_fixup),
                                     s->out_sample_rate, s->in_sample_rate, s->in_buffer_count, in_samples, &samples)
         ? (int64_t)samples : AVERROR_BUG;
}

static int invert_initial_buffer(struct ResampleContext *c, AudioData *dst, const AudioData *src,
                                 int in_count, int *out_idx, int *out_sz)
{
    uint64_t offset;
    return vive_swr_soxr_initial(&offset) ? (int)offset : AVERROR_BUG;
}
