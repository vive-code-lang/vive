/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_EMPHASIS_H
#define VIVE_FFMPEG_EMPHASIS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vem_apply(uint64_t, uint64_t *);
bool vem_coefficients(uint64_t);
bool vem_configure(uint64_t, uint64_t *);
bool vem_free(uint64_t);
bool vem_output(uint64_t, uint64_t, uint64_t *);
bool vem_plane(uint64_t, uint64_t);
bool vem_render(uint64_t, uint64_t, uint64_t);
bool vem_reserve(uint64_t);
bool vem_send(uint64_t, uint64_t, uint64_t *);
bool vive_emphasis_command(uint64_t, uint64_t *);
bool vive_emphasis_config(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_emphasis_design(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_emphasis_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_emphasis_plane(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
    uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_emphasis_slice(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
