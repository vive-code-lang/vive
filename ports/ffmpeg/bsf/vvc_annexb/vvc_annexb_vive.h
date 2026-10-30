/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_ANNEXB_H
#define VIVE_VVC_ANNEXB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vvc_array(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvc_ptl(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vvc_bad_type(uint64_t, uint64_t);
bool ff_vive_vvc_discard(uint64_t);
bool ff_vive_vvc_forward(uint64_t);
bool ff_vive_vvc_free_header(uint64_t);
bool ff_vive_vvc_free_input(uint64_t);
bool ff_vive_vvc_grow_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvc_grow_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvc_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvc_parse(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvc_props(uint64_t, uint64_t *);
bool ff_vive_vvc_receive(uint64_t, uint64_t *);
bool ff_vive_vvc_rewrite(uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_annexb_existing(const uint8_t *src, size_t size, uint64_t *pass);
bool vive_vvc_annexb_config(const uint8_t *src, size_t size, uint64_t job,
                            uint64_t *width, uint64_t *total, uint64_t *status);
bool vive_vvc_annexb_emit(const uint8_t *src, size_t size, const uint8_t *extra, size_t extra_size,
                          uint8_t *dst, size_t capacity, uint64_t *used);
bool vive_vvc_annexb_packet(const uint8_t *src, size_t size, uint64_t width, uint64_t extra_size,
                            uint64_t job, uint64_t *status);
bool vive_vvc_annexb_install(uint64_t job, uint64_t *status);
bool vive_vvc_annexb_filter(uint64_t job, uint64_t parsed, uint64_t *status);
#endif
#endif
