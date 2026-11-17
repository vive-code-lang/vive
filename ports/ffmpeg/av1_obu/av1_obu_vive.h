/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_OBU_VIVE_H
#define VIVE_AV1_OBU_VIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_a1c_emit(uint64_t job, uint64_t target, uint64_t start, uint64_t size, uint64_t at);
bool ff_vive_a1c_borrowed(uint64_t job, uint64_t start, uint64_t size);
bool ff_vive_a1c_buffer(uint64_t job, uint64_t size, uint64_t *allocated);
bool ff_vive_a1c_owned(uint64_t job, uint64_t size);
bool ff_vive_a1c_fields(uint64_t job, uint64_t profile, uint64_t level, uint64_t tier, uint64_t depth,
                        uint64_t mono, uint64_t x, uint64_t y, uint64_t position, uint64_t description,
                        uint64_t primaries, uint64_t transfer, uint64_t matrix, uint64_t range);
bool ff_vive_a1c_open_meta(uint64_t job, uint64_t *status);
bool ff_vive_a1c_header(uint64_t job, uint64_t header);
bool ff_vive_a1c_write_meta(uint64_t job);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_av1_format_filter(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_av1_format_buffer(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_av1_format_sequence(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_format_record(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_obu_probe(const uint8_t *, size_t);
bool vive_av1_annexb_probe(const uint8_t *, size_t);
bool vive_av1_config_prefix(uint64_t, uint64_t);
bool vive_av1_obu_header(const uint8_t *, size_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif

#endif

