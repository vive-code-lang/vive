/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFFTDN_SPECTRUM_ADAPTER_H
#define VIVE_AFFTDN_SPECTRUM_ADAPTER_H
#include "spectrum.h"

#define VAS_READ(ptr, count)  (const uint8_t *)(ptr), (count) * sizeof(*(ptr))
#define VAS_WRITE(ptr, count) (uint8_t *)(ptr), (count) * sizeof(*(ptr))

static bool afftdn_process_spectrum(AVFilterContext *ctx, DeNoiseChannel *d, int track_noise)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    const size_t bins = s->bin_count;
    const size_t bands = s->number_of_bands;
    const int wide = s->format == AV_SAMPLE_FMT_DBLP;
    const size_t fft_bytes = bins * s->complex_sample_size;
    uint64_t changed, noise_floor;
    if (!vive_afftdn_estimate(d->fft_out, fft_bytes, VAS_READ(d->abs_var, bins),
                              VAS_WRITE(d->prior, bins), VAS_WRITE(d->clean_data, bins),
                              VAS_WRITE(d->noisy_data, bins), VAS_WRITE(d->gain, bins),
                              wide, av_float2int(s->ratio),
                              ff_filter_link(ctx->outputs[0])->frame_count_out != 0,
                              HAVE_BIGENDIAN))
        return false;
    if (track_noise) {
        if (!vive_afftdn_track(VAS_READ(d->noisy_data, bins), av_double2int(s->floor),
                               av_float2int(s->floor_offset), av_double2int(d->noise_floor),
                               HAVE_BIGENDIAN, &changed, &noise_floor))
            return false;
        if (changed) {
            d->noise_floor = av_int2double(noise_floor);
            if (!vdn_set_parameters(s, d, 1, 1))
                return false;
        }
    }
    return vive_afftdn_mask(VAS_READ(d->clean_data, bins), VAS_READ(s->bin2band, bins),
                            VAS_READ(s->band_alpha, bands), VAS_READ(s->band_beta, bands),
                            VAS_READ(d->spread_function, bands * bands),
                            VAS_READ(d->abs_var, bins), VAS_READ(d->min_abs_var, bins),
                            VAS_WRITE(d->band_excit, bands), VAS_WRITE(d->prior_band_excit, bands),
                            VAS_WRITE(d->band_amt, bands), VAS_WRITE(d->amt, bins),
                            VAS_WRITE(d->gain, bins), av_double2int(d->max_gain), HAVE_BIGENDIAN) &&
           vive_afftdn_smooth(VAS_READ(d->gain, bins), VAS_WRITE(d->smoothed_gain, bins),
                              s->gain_smooth, HAVE_BIGENDIAN) &&
           vive_afftdn_apply_gain(VAS_READ(d->smoothed_gain, bins), d->fft_out, fft_bytes,
                                  wide, HAVE_BIGENDIAN);
}

static bool afftdn_synthesize(AudioFFTDeNoiseContext *s, DeNoiseChannel *d)
{
    const size_t n = s->window_length;
    return vive_afftdn_synthesis(d->fft_in, n * s->sample_size, VAS_READ(s->window, n),
                                 VAS_WRITE(d->out_samples, n), s->format == AV_SAMPLE_FMT_DBLP,
                                 HAVE_BIGENDIAN);
}

#undef VAS_READ
#undef VAS_WRITE
#endif
