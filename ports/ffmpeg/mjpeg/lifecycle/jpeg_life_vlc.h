/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_life_vive.h"

int ff_mjpeg_build_vlc(VLC *vlc, const uint8_t *counts, const uint8_t *values,
                       int is_ac, void *logctx)
{
    int8_t lengths[256];
    uint16_t symbols[256];
    uint64_t n;
    if (!vive_mjpeg_life_code_lengths(counts, 17, (uint8_t *)lengths, sizeof(lengths), &n) ||
        !vive_mjpeg_life_vlc_symbols(values, n, (uint8_t *)symbols, sizeof(symbols),
                                     is_ac, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    return ff_vlc_init_from_lengths(vlc, 9, n, lengths, 1, symbols, 2, 2, 0, 0, logctx);
}
