/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LATM_MUX_H
#define VIVE_FFMPEG_LATM_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_latm_mux_offset(uint64_t, uint64_t, uint64_t);
bool ff_latm_mux_remember(uint64_t, uint64_t, uint64_t);
bool ff_latm_mux_retain(uint64_t);
bool ff_latm_mux_counter(uint64_t, uint64_t);
bool ff_latm_mux_raw(uint64_t);
bool ff_latm_mux_emit(uint64_t, uint64_t);
bool ff_latm_mux_error(uint64_t, uint64_t, uint64_t);

bool vive_latm_mux_header(uint64_t, const uint8_t *, size_t, uint64_t);
bool vive_latm_mux_packet(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_latm_mux_filter(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
