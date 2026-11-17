/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr.h>

static unsigned int read_sbr_header(SpectralBandReplication *s, GetBitContext *gb, int usac)
{
    const uint64_t start = get_bits_count(gb);
    const uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)gb->size_in_bits_plus8;
    SpectrumParameters *p = &s->spectrum_params;
    uint8_t spectrum[] = { p->bs_start_freq, p->bs_stop_freq, p->bs_xover_band,
                           p->bs_freq_scale, p->bs_alter_scale, p->bs_noise_bands };
    uint64_t end, amp, reset, bands, gains, interp, smooth, rebuild;
    vive_aac_sbr_header(gb->buffer, get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE,
                        spectrum, sizeof(spectrum), start, cap, usac, s->bs_amp_res_header,
                        s->reset, s->bs_limiter_bands, &end, &amp, &reset, &bands, &gains,
                        &interp, &smooth, &rebuild);
    s->start = 1;
    s->ready_for_dequant = 0;
    s->usac = usac;
    s->bs_amp_res_header = amp;
    *p = (SpectrumParameters){ .bs_start_freq = spectrum[0], .bs_stop_freq = spectrum[1],
                               .bs_xover_band = spectrum[2], .bs_freq_scale = spectrum[3],
                               .bs_alter_scale = spectrum[4], .bs_noise_bands = spectrum[5] };
    s->reset = reset;
    s->bs_limiter_bands = bands;
    s->bs_limiter_gains = gains;
    s->bs_interpol_freq = interp;
    s->bs_smoothing_mode = smooth;
    skip_bits_long(gb, (int)(end - start));
    if (rebuild)
        sbr_make_f_tablelim(s);
    return end - start;
}
