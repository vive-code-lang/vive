/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KP_SEGMENT_EXPORTS_H
#define VIVE_J2KP_SEGMENT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_j2kp_allocate_segments(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_copy_packet_data(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_j2kp_length_increment(uint64_t, uint64_t *);
bool ff_j2kp_pad_data(uint64_t, uint64_t);
bool ff_j2kp_pass_count(uint64_t, uint64_t *);
bool ff_j2kp_read_length(uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_resize_data(uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_save_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_j2kp_save_length(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_save_payload(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_j2kp_segment_diagnostic(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_terminate_data(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2kp_payload(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_j2kp_segments(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
