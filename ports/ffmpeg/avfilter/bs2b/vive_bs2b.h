/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_BS2B_H
#define VIVE_FFMPEG_BS2B_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Public option values from libbs2b 3.1.0 (COPYING.libbs2b). */
enum {
    BS2B_DEFAULT_CLEVEL = (45 << 16) | 700,
    BS2B_CMOY_CLEVEL = (60 << 16) | 700,
    BS2B_JMEIER_CLEVEL = (95 << 16) | 650,
    BS2B_MAXFCUT = 2000,
    BS2B_MAXFEED = 150
};

bool vbs_pow10(uint64_t, uint64_t *);
bool vbs_pow2(uint64_t, uint64_t *);
bool vbs_log10(uint64_t, uint64_t *);
bool vbs_exp(uint64_t, uint64_t *);
bool vbs_allocate(uint64_t, uint64_t, uint64_t *);
bool vbs_properties(uint64_t, uint64_t, uint64_t *);
bool vbs_filter(uint64_t, uint64_t, uint64_t);
bool vbs_drop(uint64_t);
bool vbs_send(uint64_t, uint64_t, uint64_t *);
bool vive_bauer_profile(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_bauer_setup(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t *);
bool vive_bauer_pcm(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                    uint8_t *, size_t, uint64_t, uint64_t);
bool vive_bauer_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
