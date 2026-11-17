/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DERIVATIVE_H
#define VIVE_FFMPEG_DERIVATIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdr_clear_history(uint64_t);
bool vdr_make_output(uint64_t, uint64_t, uint64_t *);
bool vdr_make_history(uint64_t);
bool vdr_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdr_free(uint64_t);
bool vdr_send(uint64_t, uint64_t, uint64_t *);

bool vive_derivative_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t);
bool vive_derivative_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);
#endif
