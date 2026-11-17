/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_THREADS_H
#define VIVE_FFMPEG_AVC_THREADS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_thread_rebase(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_thread_user(uint64_t, uint64_t *);
bool vive_avc_thread_update(uint64_t, uint64_t, uint64_t *);
bool vive_avc_thread_bytes(const uint8_t *, size_t, uint8_t *, size_t);
#endif
bool vvath_shape(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *);
bool vvath_blocks(uint64_t);
bool vvath_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *);
bool vvath_parameter(uint64_t, uint64_t, uint64_t);
bool vvath_active(uint64_t);
bool vvath_geometry(uint64_t);
bool vvath_header(uint64_t, uint64_t *);
bool vvath_header_error(uint64_t);
bool vvath_structure(uint64_t);
bool vvath_replace(uint64_t, uint64_t, uint64_t *);
bool vvath_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvath_write(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvath_decoder(uint64_t);
bool vvath_framing(uint64_t, uint64_t *, uint64_t *);
bool vvath_set_framing(uint64_t, uint64_t, uint64_t);
bool vvath_stream_recovery(uint64_t);
bool vvath_sei(uint64_t, uint64_t *);
bool vvath_sei_build(uint64_t);
bool vvath_pending(uint64_t, uint64_t *, uint64_t *);
bool vvath_marking(uint64_t, uint64_t *);
bool vvath_prev_poc(uint64_t);
bool vvath_complete(uint64_t);
#endif
