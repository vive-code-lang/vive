/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_IIR_RESPONSE_API_H
#define VIVE_FFMPEG_IIR_RESPONSE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_iir_response_layout(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_iir_response_plot(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_response_labels(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
#endif
