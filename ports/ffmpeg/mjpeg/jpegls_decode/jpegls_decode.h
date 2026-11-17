/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_JPEGLS_DECODE_H
#define VIVE_FFMPEG_JPEGLS_DECODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "jls_entropy.h"
#include "jls_line_vive.h"
#include "lse_vive.h"

bool ff_vive_jls_parameters(uint64_t, uint64_t, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_jls_start_scan(uint64_t);
bool ff_vive_jls_clear_row(uint64_t);
bool ff_vive_jls_restart(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jls_reset_context(uint64_t);
bool ff_vive_jls_sample_size(uint64_t, uint64_t *);
bool ff_vive_jls_decode_samples(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jls_component(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jls_report(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jls_color(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jls_normalize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t);

bool vive_jls_color_row(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_jls_normalize_row(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t);
bool vive_jls_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
