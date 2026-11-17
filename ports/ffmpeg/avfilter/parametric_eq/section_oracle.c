/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavfilter/af_anequalizer.c"

__attribute__((visibility("default")))
void oracle_equalizer(uint8_t *bytes, int type, double freq, double width, double gain, int rate)
{
    EqualizatorFilter band = { .type = type, .freq = freq, .width = width, .gain = gain };
    memcpy(band.section, bytes, sizeof(band.section));
    equalizer(&band, rate);
    memcpy(bytes, band.section, sizeof(band.section));
}

__attribute__((visibility("default")))
void oracle_samples(uint8_t *bytes, double *pcm, int n)
{
    FoSection sections[2];
    memcpy(sections, bytes, sizeof(sections));
    for (int i = 0; i < n; i++)
        pcm[i] = process_sample(sections, pcm[i]);
    memcpy(bytes, sections, sizeof(sections));
}
