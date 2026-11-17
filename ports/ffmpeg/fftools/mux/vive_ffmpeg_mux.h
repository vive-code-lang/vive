/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MUX_H
#define VIVE_FFMPEG_MUX_H
#include <stdbool.h>
#include <stdint.h>

bool ffmo_drop_input(uint64_t);
bool ffmo_encoded(uint64_t, uint64_t *);
bool ffmo_error(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffmo_filtered(uint64_t, uint64_t *);
bool ffmo_heartbeat(uint64_t, uint64_t *);
bool ffmo_key(uint64_t, uint64_t *);
bool ffmo_pull(uint64_t, uint64_t *);
bool ffmo_push(uint64_t, uint64_t, uint64_t *);
bool ffmo_queue_receive(uint64_t, uint64_t *);
bool ffmo_queue_send(uint64_t, uint64_t, uint64_t *);
bool ffmo_queued(uint64_t, uint64_t *);
bool ffmo_rescale(uint64_t);
bool ffmo_streamcopy(uint64_t, uint64_t *);
bool ffmo_timebase(uint64_t);
bool ffmo_write(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffmx_filter(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffmx_finish_stream(uint64_t, uint64_t);
bool ffmx_initialize(uint64_t, uint64_t *);
bool ffmx_message(uint64_t, uint64_t);
bool ffmx_name(uint64_t);
bool ffmx_receive(uint64_t, uint64_t *, uint64_t *);
bool ffmx_release(uint64_t);
bool ffmx_route(uint64_t, uint64_t);
bool ffmx_unref(uint64_t);
bool vive_ffmpeg_mux_filter(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_ffmpeg_mux_worker(uint64_t x0, uint64_t x1, uint64_t *result);
#endif
