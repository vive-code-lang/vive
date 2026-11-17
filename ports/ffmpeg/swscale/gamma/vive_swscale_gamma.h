/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GAMMA_H
#define VIVE_SWSCALE_GAMMA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_gamma_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_gamma_rows(uint64_t, uint64_t, uint64_t);
bool vive_sws_gamma_pixels(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool ff_vive_sws_gamma_allocate(uint64_t, uint64_t *);
bool ff_vive_sws_gamma_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_gamma_lend(uint64_t, uint64_t);
#endif
