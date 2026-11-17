/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CRUSHER_H
#define VIVE_FFMPEG_CRUSHER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool va_cr_sin(uint64_t, uint64_t *);
bool va_cr_log(uint64_t, uint64_t *);
bool va_cr_exp(uint64_t, uint64_t *);
bool va_cr_exp2(uint64_t, uint64_t *);
bool va_cr_round(uint64_t, uint64_t *);
bool va_cr_round_float(uint64_t, uint64_t *);
bool va_cr_mod_one(uint64_t, uint64_t *);

bool vive_crusher_config(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_crusher_audio(const uint8_t *, size_t, uint8_t *, size_t,
                       uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
