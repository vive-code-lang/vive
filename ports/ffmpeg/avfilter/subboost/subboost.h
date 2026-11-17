/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SUBBOOST_H
#define VIVE_FFMPEG_SUBBOOST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vsb_history(uint64_t, uint64_t, uint64_t);
bool vsb_coefficients(uint64_t, uint64_t *);
bool vsb_option(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsb_layout(uint64_t, uint64_t *);
bool vsb_select(uint64_t);
bool vsb_output(uint64_t, uint64_t, uint64_t *);
bool vsb_apply(uint64_t, uint64_t, uint64_t);
bool vsb_plane(uint64_t, uint64_t);
bool vsb_free(uint64_t);
bool vsb_send(uint64_t, uint64_t, uint64_t *);

bool vive_subboost_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_subboost_samples(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_subboost_setup(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_subboost_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_subboost_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_subboost_frame(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
