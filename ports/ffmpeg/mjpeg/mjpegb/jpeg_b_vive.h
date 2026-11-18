/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_B_H
#define VIVE_MJPEG_B_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_mjpb_begin(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpb_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mjpb_bad_tag(uint64_t);
bool ff_vive_mjpb_field_size(uint64_t, uint64_t);
bool ff_vive_mjpb_offset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpb_bind(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpb_marker(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mjpb_flags(uint64_t, uint64_t *);
bool ff_vive_mjpb_set_skip(uint64_t, uint64_t);
bool ff_vive_mjpb_drain(uint64_t);
bool ff_vive_mjpb_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mjpb_bottom(uint64_t, uint64_t);
bool ff_vive_mjpb_no_picture(uint64_t);
bool ff_vive_mjpb_move(uint64_t);
bool ff_vive_mjpb_deliver(uint64_t);
bool ff_vive_mjpb_qscale(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mjpb_note_qp(uint64_t, uint64_t);
bool vive_mjpegb_frame(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpegb_word(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
