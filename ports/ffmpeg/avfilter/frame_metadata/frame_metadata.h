/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FRAME_METADATA_H
#define VIVE_FFMPEG_FRAME_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vmd_warn(uint64_t, uint64_t);
bool vmd_parse(uint64_t, uint64_t *);
bool vmd_open(uint64_t, uint64_t, uint64_t *);
bool vmd_direct(uint64_t);
bool vmd_text(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmd_numbers(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmd_evaluate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmd_lookup(uint64_t, uint64_t *, uint64_t *);
bool vmd_next(uint64_t, uint64_t, uint64_t *);
bool vmd_change(uint64_t, uint64_t);
bool vmd_clear(uint64_t);
bool vmd_header(uint64_t);
bool vmd_print_entry(uint64_t, uint64_t, uint64_t);
bool vmd_free(uint64_t);
bool vmd_send(uint64_t, uint64_t, uint64_t *);

bool vive_metadata_init(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_metadata_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_metadata_text(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
