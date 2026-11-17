/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SBR_GAIN_H
#define VIVE_AAC_SBR_GAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VIVE_GAIN_INPUT const uint8_t *, size_t
#define VIVE_GAIN_OUTPUT uint8_t *, size_t
#define VIVE_GAIN_PROFILE(kind) \
bool vive_aac_sbr_gain_##kind(VIVE_GAIN_INPUT, VIVE_GAIN_INPUT, VIVE_GAIN_INPUT, VIVE_GAIN_INPUT, \
                             VIVE_GAIN_INPUT, VIVE_GAIN_INPUT, VIVE_GAIN_INPUT, \
                             VIVE_GAIN_OUTPUT, VIVE_GAIN_OUTPUT, VIVE_GAIN_OUTPUT, \
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
VIVE_GAIN_PROFILE(float);
VIVE_GAIN_PROFILE(fixed);
#undef VIVE_GAIN_PROFILE
#undef VIVE_GAIN_INPUT
#undef VIVE_GAIN_OUTPUT
#endif
