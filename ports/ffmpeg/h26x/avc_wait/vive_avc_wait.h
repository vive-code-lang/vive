/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_WAIT_H
#define VIVE_AVC_WAIT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdpw_subpartition(uint64_t, uint64_t, uint64_t *);
bool vdpw_motion(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdpw_reference(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdpw_await(uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_wait_references(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
