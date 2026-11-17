/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SIGNAL_SOURCES_H
#define VIVE_FFMPEG_SIGNAL_SOURCES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vss_fmod(uint64_t, uint64_t, uint64_t *);
bool vss_entropy(uint64_t *);
bool vss_sample_format(uint64_t, uint64_t, uint64_t *);
bool vss_sample_rate(uint64_t, uint64_t *);
bool vss_layout(uint64_t, uint64_t, uint64_t *);
bool vss_invalid_request(uint64_t, uint64_t);
bool vss_eof(uint64_t, uint64_t);
bool vss_allocate(uint64_t, uint64_t, uint64_t *);
bool vss_generate(uint64_t, uint64_t);
bool vss_free(uint64_t);
bool vss_deliver(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_source_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_source_duration(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_source_formats(uint64_t, uint64_t, uint64_t *);
bool vive_source_sine_table(uint8_t *, size_t);
bool vive_source_sine_phase(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_source_sine_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_source_noise_seed(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
typedef bool ViveNoisePlane(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t);
ViveNoisePlane vive_source_noise_white, vive_source_noise_pink, vive_source_noise_brown,
               vive_source_noise_blue, vive_source_noise_violet, vive_source_noise_velvet;
#endif
