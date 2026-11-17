/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPDIF_DTS_H
#define VIVE_FFMPEG_SPDIF_DTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_spdif_dts_header(uint64_t context, const uint8_t *data, size_t available,
                           uint64_t size, uint64_t *status);
bool vive_spdif_dts_payload(const uint8_t *data, size_t available, uint8_t *out,
                            size_t capacity, uint64_t count);

bool ff_vive_spdif_dts_config(uint64_t context, uint64_t *rate, uint64_t *fallback,
                              uint64_t *skip, uint64_t *outgoing);
bool ff_vive_spdif_dts_swap(uint64_t context);
bool ff_vive_spdif_dts_burst(uint64_t context, uint64_t kind, uint64_t period);
bool ff_vive_spdif_dts_lengths(uint64_t context, uint64_t bytes, uint64_t code);
bool ff_vive_spdif_dts_countdown(uint64_t context, uint64_t skip);
bool ff_vive_spdif_dts_nopreamble(uint64_t context);
bool ff_vive_spdif_dts_output(uint64_t context, const uint8_t *data, size_t available,
                              uint64_t count, uint64_t *status);
bool ff_vive_spdif_dts_notice(uint64_t context, uint64_t reason, uint64_t a, uint64_t b, uint64_t c);
bool ff_vive_spdif_dts_errors(uint64_t *invalid, uint64_t *corrupt, uint64_t *unsupported);
#endif
