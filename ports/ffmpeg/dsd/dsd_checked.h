/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DSD_H
#define VIVE_FFMPEG_DSD_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool vive_dsd_fir_tables(uint8_t *, size_t, uint8_t *, size_t);
bool vive_dsd_translate(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dsd_in_place(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dsd_initialize(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dsd_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dsd_frame(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_dsd_channel_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dsd_tables(uint64_t);
bool ff_vive_dsd_contexts(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsd_initialize(uint64_t, uint64_t, uint64_t);
bool ff_vive_dsd_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsd_execute(uint64_t, uint64_t);
#endif
