/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_XEVD_H
#define VIVE_EVC_XEVD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_xevd_open(uint64_t, uint64_t *);
bool vive_xevd_receive(uint64_t, uint64_t *);
bool vive_xevd_close(uint64_t, uint64_t *);
bool vive_xevd_threads(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_xevd_copy_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_xd_errors(uint64_t job, uint64_t *again, uint64_t *eof, uint64_t *external, uint64_t *invalid, uint64_t *oom);
bool ff_vive_xd_threads(uint64_t job, uint64_t *requested, uint64_t *cpus, uint64_t *maximum);
bool ff_vive_xd_create(uint64_t job, uint64_t count, uint64_t *ok);
bool ff_vive_xd_new_packet(uint64_t job, uint64_t *ok);
bool ff_vive_xd_destroy(uint64_t job);
bool ff_vive_xd_draining(uint64_t job, uint64_t flag);
bool ff_vive_xd_free_packet(uint64_t job, uint64_t which);
bool ff_vive_xd_unref_input(uint64_t job);
bool ff_vive_xd_acquire(uint64_t job, uint64_t *status, uint64_t *bytes, uint64_t *drain);
bool ff_vive_xd_rotate(uint64_t job, uint64_t *ok);
bool ff_vive_xd_info(uint64_t job, uint64_t offset, uint64_t *status, uint64_t *length);
bool ff_vive_xd_decode(uint64_t job, uint64_t offset, uint64_t length, uint64_t *status, uint64_t *is_sps, uint64_t *consumed, uint64_t *frame, uint64_t *intra);
bool ff_vive_xd_pull(uint64_t job, uint64_t *status, uint64_t *delayed, uint64_t *finished, uint64_t *present);
bool ff_vive_xd_mark_key(uint64_t job);
bool ff_vive_xd_format_begin(uint64_t job);
bool ff_vive_xd_query(uint64_t job, uint64_t field, uint64_t *status, uint64_t *color);
bool ff_vive_xd_color_codes(uint64_t job, uint64_t *gray, uint64_t *y420, uint64_t *y422, uint64_t *y444);
bool ff_vive_xd_format_set(uint64_t job, uint64_t format);
bool ff_vive_xd_stream_error(uint64_t job, uint64_t field);
bool ff_vive_xd_image(uint64_t job, uint64_t *cs, uint64_t *width, uint64_t *height, uint64_t *old_width, uint64_t *old_height);
bool ff_vive_xd_dimensions(uint64_t job, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vive_xd_buffer(uint64_t job, uint64_t *status);
bool ff_vive_xd_layout(uint64_t job, uint64_t *planes, uint64_t *hshift, uint64_t *vshift);
bool ff_vive_xd_transfer(uint64_t job, uint64_t plane, uint64_t width, uint64_t rows);
bool ff_vive_xd_image_packet(uint64_t job, uint64_t *exists);
bool ff_vive_xd_frame_props(uint64_t job, uint64_t *status);
bool ff_vive_xd_stamp(uint64_t job);
bool ff_vive_xd_unref_frame(uint64_t job);
bool ff_vive_xd_release_image(uint64_t job);
bool ff_vive_xd_note(uint64_t job, uint64_t event, uint64_t a, uint64_t b);
#endif
