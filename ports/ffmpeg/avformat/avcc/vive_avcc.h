/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVCC_H
#define VIVE_FFMPEG_AVCC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_avcc_convert(const uint8_t *, size_t, uint64_t *);
bool vive_avcc_annexb_plan(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_avcc_annexb_write(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_avcc_write_record(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_avcc_sps(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcc_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcc_close(uint64_t, uint64_t);
bool ff_vive_avcc_append(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avcc_group_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcc_group_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcc_byte(uint64_t, uint64_t);
bool ff_vive_avcc_write_group(uint64_t, uint64_t);
bool ff_vive_avcc_parse_sps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
