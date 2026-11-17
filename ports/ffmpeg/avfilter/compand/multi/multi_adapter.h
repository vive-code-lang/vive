/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "multi.h"
#include "vive_compand.h"
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"

static AVFilterLink *mcompand_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

static MCompandContext *mcompand_state(uint64_t link)
{
    return mcompand_link(link)->src->priv;
}

static CompBand *mcompand_band(uint64_t band)
{
    return (CompBand *)(uintptr_t)band;
}

static AVFrame *mcompand_shell(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

static uint8_t *mcompand_plane(uint64_t frame, unsigned channel)
{
    return mcompand_shell(frame)->extended_data[channel];
}

bool vmc_allocate_bands(uint64_t link, uint64_t count)
{
    MCompandContext *s = mcompand_state(link);
    s->bands = av_calloc(count, sizeof(*s->bands));
    if (s->bands)
        s->allocated_bands = count;
    return s->bands != NULL;
}

bool vmc_resolve_band(uint64_t link, uint64_t index, uint64_t *band)
{
    *band = (uintptr_t)&mcompand_state(link)->bands[index];
    return true;
}

bool vmc_allocate_channels(uint64_t band, uint64_t channels)
{
    CompBand *b = mcompand_band(band);
    b->attack_rate = av_calloc(channels, sizeof(*b->attack_rate));
    b->decay_rate = av_calloc(channels, sizeof(*b->decay_rate));
    b->volume = av_calloc(channels, sizeof(*b->volume));
    return b->attack_rate && b->decay_rate && b->volume;
}

bool vmc_store_rates(uint64_t band, uint64_t ch, uint64_t attack, uint64_t decay)
{
    CompBand *b = mcompand_band(band);
    b->attack_rate[ch] = av_int2double(attack);
    b->decay_rate[ch] = av_int2double(decay);
    return true;
}

bool vmc_initial_level(uint64_t band, uint64_t ch, uint64_t level)
{
    mcompand_band(band)->volume[ch] = av_int2double(level);
    return true;
}

bool vmc_prepare_curve(uint64_t link, uint64_t band, const uint8_t *data, size_t size,
                       uint64_t points, uint64_t knee, uint64_t *status)
{
    CompandT *curve = &mcompand_band(band)->transfer_fn;
    uint64_t min_in, min_out, error;
    curve->nb_segments = (points + 4) * 2;
    curve->segments = av_calloc(curve->nb_segments, sizeof(*curve->segments));
    if (!curve->segments) {
        *status = ENOMEM;
        return true;
    }
    if (!vive_compand_curve((uintptr_t)mcompand_link(link)->src, data, size,
                            (uint8_t *)curve->segments, (size_t)curve->nb_segments * sizeof(*curve->segments),
                            knee, 0, ',', &min_in, &min_out, &error))
        return false;
    curve->in_min_lin = av_int2double(min_in);
    curve->out_min_lin = av_int2double(min_out);
    *status = error ? EINVAL : 0;
    return true;
}

bool vmc_set_frequency(uint64_t band, uint64_t frequency)
{
    mcompand_band(band)->topfreq = av_int2double(frequency);
    return true;
}

bool vmc_prepare_split(uint64_t band, uint64_t frequency, uint64_t rate, uint64_t channels, uint64_t *status)
{
    Crossover *filter = &mcompand_band(band)->filter;
    if (!vive_mcompand_coefficients((uint8_t *)filter->coefs, sizeof(filter->coefs), frequency, rate, status))
        return false;
    if (*status)
        return true;
    filter->previous = av_calloc(channels, sizeof(*filter->previous));
    if (!filter->previous)
        *status = ENOMEM;
    return true;
}

bool vmc_prepare_delay(uint64_t link, uint64_t band, uint64_t capacity)
{
    CompBand *b = mcompand_band(band);
    b->delay_buf = ff_get_audio_buffer(mcompand_link(link), capacity);
    return b->delay_buf != NULL;
}

bool vmc_finish(uint64_t link, uint64_t bands, uint64_t capacity)
{
    MCompandContext *s = mcompand_state(link);
    s->nb_bands = bands;
    s->delay_buf_size = capacity;
    return true;
}

bool vmc_diagnostic(uint64_t link, uint64_t message, uint64_t value, uint64_t rate)
{
    static const char *const errors[] = {
        NULL, "at least one attacks/decays rate is mandatory\n",
        "number of attacks rate plus decays rate must be even\n",
        "transfer function curve in dB must be set\n", "transfer points missing\n",
        "transfer points parsing failed\n", "crossover_frequency is missing\n"
    };
    AVFilterContext *ctx = mcompand_link(link)->src;
    if (message == 7)
        av_log(ctx, AV_LOG_ERROR, "crossover_frequency: %f, should be >=0 and lower than half of sample rate: %f.\n",
               av_int2double(value), av_int2double(rate));
    else
        av_log(ctx, AV_LOG_ERROR, "%s", errors[message]);
    return true;
}

static int config_output(AVFilterLink *outlink)
{
    MCompandContext *s = outlink->src->priv;
    uint64_t status;
    uint8_t visible[8];
    if (!vive_mcompand_config((uintptr_t)outlink, (const uint8_t *)s->args, strlen(s->args),
                              visible, sizeof(visible), outlink->ch_layout.nb_channels, outlink->sample_rate, &status))
        return AVERROR_BUG;
    s->args[AV_RL64(visible)] = 0;
    return -(int)status;
}

static void clear_band_buffers(MCompandContext *s)
{
    av_frame_free(&s->band_buf1);
    av_frame_free(&s->band_buf2);
    av_frame_free(&s->band_buf3);
    s->band_samples = 0;
}

bool vmc_free_band(uint64_t ctx, uint64_t index)
{
    MCompandContext *s = (MCompandContext *)(uintptr_t)ctx;
    CompBand *b = &s->bands[index];
    av_freep(&b->attack_rate);
    av_freep(&b->decay_rate);
    av_freep(&b->volume);
    av_freep(&b->transfer_fn.segments);
    av_freep(&b->filter.previous);
    av_frame_free(&b->delay_buf);
    return true;
}

bool vmc_release_bands(uint64_t ctx)
{
    MCompandContext *s = (MCompandContext *)(uintptr_t)ctx;
    av_freep(&s->bands);
    s->allocated_bands = 0;
    return true;
}

static void uninit(AVFilterContext *ctx)
{
    MCompandContext *s = ctx->priv;
    clear_band_buffers(s);
    vive_mcompand_uninit((uintptr_t)s, s->allocated_bands);
}

bool vmc_allocate_frame(uint64_t link, uint64_t samples, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(mcompand_link(link), samples);
    return *raw != 0;
}

bool vmc_free_frame(uint64_t raw)
{
    AVFrame *frame = mcompand_shell(raw);
    av_frame_free(&frame);
    return true;
}

bool vmc_forward(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(mcompand_link(link), mcompand_shell(raw));
    return true;
}

bool vmc_reuse_pts(uint64_t src, uint64_t dst)
{
    mcompand_shell(dst)->pts = mcompand_shell(src)->pts;
    return true;
}

bool vmc_clear_scratch(uint64_t link)
{
    clear_band_buffers(mcompand_state(link));
    return true;
}

bool vmc_allocate_scratch(uint64_t link, uint64_t index, uint64_t samples)
{
    MCompandContext *s = mcompand_state(link);
    AVFrame **slots[] = { &s->band_buf1, &s->band_buf2, &s->band_buf3 };
    *slots[index] = ff_get_audio_buffer(mcompand_link(link), samples);
    return *slots[index] != NULL;
}

bool vmc_set_capacity(uint64_t link, uint64_t samples)
{
    mcompand_state(link)->band_samples = samples;
    return true;
}

bool vmc_buffers(uint64_t link, uint64_t *first, uint64_t *second, uint64_t *third)
{
    MCompandContext *s = mcompand_state(link);
    *first = (uintptr_t)s->band_buf1;
    *second = (uintptr_t)s->band_buf2;
    *third = (uintptr_t)s->band_buf3;
    return true;
}

bool vmc_band_at(uint64_t link, uint64_t index, uint64_t *band, uint64_t *freq)
{
    CompBand *b = &mcompand_state(link)->bands[index];
    *band = (uintptr_t)b;
    *freq = av_double2int(b->topfreq);
    return true;
}

bool vmc_split_planes(uint64_t band, uint64_t ch, uint64_t src, uint64_t low, uint64_t high, uint64_t samples)
{
    Crossover *filter = &mcompand_band(band)->filter;
    size_t size = samples * sizeof(double);
    uint64_t next;
    if (!vive_mcompand_crossover(mcompand_plane(src, ch), size, mcompand_plane(low, ch), size,
                                 mcompand_plane(high, ch), size, (const uint8_t *)filter->coefs, sizeof(filter->coefs),
                                 (uint8_t *)&filter->previous[ch], sizeof(*filter->previous),
                                 filter->pos, samples, HAVE_BIGENDIAN, &next))
        return false;
    filter->pos = next;
    return true;
}

bool vmc_channel(uint64_t link, uint64_t band, uint64_t ch, uint64_t src, uint64_t dst, uint64_t samples)
{
    MCompandContext *s = mcompand_state(link);
    CompBand *b = mcompand_band(band);
    CompandT *curve = &b->transfer_fn;
    size_t size = samples * sizeof(double);
    uint64_t level, position, used;
    if (!vive_mcompand_samples(mcompand_plane(src, ch), size, mcompand_plane(dst, ch), size,
                               b->delay_buf ? b->delay_buf->extended_data[ch] : NULL,
                               s->delay_buf_size * sizeof(double), (const uint8_t *)curve->segments,
                               (size_t)curve->nb_segments * sizeof(*curve->segments),
                               av_double2int(curve->in_min_lin), av_double2int(curve->out_min_lin),
                               av_double2int(b->attack_rate[ch]), av_double2int(b->decay_rate[ch]),
                               av_double2int(b->volume[ch]), s->delay_buf_size, b->delay_size,
                               b->delay_buf_ptr, b->delay_buf_cnt, HAVE_BIGENDIAN, &level, &position, &used))
        return false;
    b->volume[ch] = av_int2double(level);
    b->delay_buf_ptr = position;
    b->delay_buf_cnt = used;
    return true;
}

bool vmc_accumulate(uint64_t ch, uint64_t src, uint64_t dst, uint64_t samples)
{
    size_t size = samples * sizeof(double);
    return vive_mcompand_accumulate(mcompand_plane(src, ch), size, mcompand_plane(dst, ch), size, HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    AVFilterLink *out = inlink->dst->outputs[0];
    MCompandContext *s = inlink->dst->priv;
    uint64_t status;
    return vive_mcompand_frame((uintptr_t)out, (uintptr_t)in, in->nb_samples, s->band_samples, s->nb_bands,
                               out->ch_layout.nb_channels, AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}
