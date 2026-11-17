/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RUBBERBAND_HOST_H
#define VIVE_RUBBERBAND_HOST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vrb_new(uint64_t rate, uint64_t channels, uint64_t flags, uint64_t ratio, uint64_t pitch, uint64_t *handle);
bool vrb_delete(uint64_t handle);
bool vrb_bind(uint64_t host, uint64_t handle);
bool vrb_required(uint64_t handle, uint64_t *count);
bool vrb_option(uint64_t command, uint64_t *status);
bool vrb_scales(uint64_t host, uint64_t *tempo, uint64_t *pitch);
bool vrb_ratio(uint64_t handle, uint64_t ratio);
bool vrb_pitch(uint64_t handle, uint64_t pitch);
bool vrb_downstream(uint64_t h, uint64_t *code);
bool vrb_upstream(uint64_t h, uint64_t code);
bool vrb_consume(uint64_t host, uint64_t count, uint64_t *code, uint64_t *raw);
bool vrb_ack(uint64_t host, uint64_t *changed, uint64_t *code);
bool vrb_frame_info(uint64_t frame, uint64_t *samples, uint64_t *pts);
bool vrb_process(uint64_t handle, uint64_t frame, uint64_t count, uint64_t eof);
bool vrb_available(uint64_t h, uint64_t *count);
bool vrb_allocate(uint64_t host, uint64_t count, uint64_t *raw);
bool vrb_frame_pts(uint64_t frame, uint64_t pts);
bool vrb_retrieve(uint64_t handle, uint64_t frame, uint64_t count, uint64_t *actual);
bool vrb_frame_count(uint64_t frame, uint64_t count);
bool vrb_free(uint64_t raw);
bool vrb_send(uint64_t h, uint64_t frame, uint64_t *code);
bool vrb_queued(uint64_t h, uint64_t *samples);
bool vrb_ready(uint64_t h);
bool vrb_end(uint64_t h, uint64_t code, uint64_t pts);
bool vrb_wanted(uint64_t h, uint64_t *yes);
bool vrb_request(uint64_t h);

bool vive_rubberband_activate(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rubberband_close(uint64_t);
bool vive_rubberband_command(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rubberband_config(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rubberband_options(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *);
#endif
