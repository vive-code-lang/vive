/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DOVI_H
#define VIVE_FFMPEG_DOVI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dovi_context_reset(uint64_t, uint64_t, uint64_t);
bool vive_dovi_context_replace(uint64_t, uint64_t, uint64_t);
bool vive_dovi_hevc_profile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_get_metadata(uint64_t, uint64_t *, uint64_t *);
bool vive_dovi_attach_metadata(uint64_t, uint64_t);
bool vive_dovi_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_emdf(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_copy_payload(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_body(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_mapping(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_extensions(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
