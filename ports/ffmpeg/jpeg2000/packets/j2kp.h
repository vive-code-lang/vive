/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KP_H
#define VIVE_J2KP_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool ff_j2kp_node_get(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_node_set(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_combine(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2kp_bits(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_align(const uint8_t *, size_t, uint64_t *);
bool vive_j2kp_passes(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_lblock(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_tree(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
