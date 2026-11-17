/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_ASYNC_H
#define FFMPEG_VIVE_URL_ASYNC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_async_close(uint64_t);
bool vive_url_async_interrupted(uint64_t, uint64_t *);
bool vive_url_async_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_async_pull(uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_url_async_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_async_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_async_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_async_worker(uint64_t, uint64_t);
bool ff_vive_async_abort(uint64_t);
bool ff_vive_async_abort_state(uint64_t, uint64_t *);
bool ff_vive_async_child_error(uint64_t, uint64_t);
bool ff_vive_async_child_info(uint64_t);
bool ff_vive_async_child_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_async_child_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_async_close_child(uint64_t);
bool ff_vive_async_complete_seek(uint64_t, uint64_t);
bool ff_vive_async_destroy(uint64_t, uint64_t);
bool ff_vive_async_drain(uint64_t, uint64_t);
bool ff_vive_async_external_interrupt(uint64_t, uint64_t *);
bool ff_vive_async_fill(uint64_t, uint64_t, uint64_t *);
bool ff_vive_async_free_space(uint64_t, uint64_t *);
bool ff_vive_async_initialize(uint64_t, uint64_t, uint64_t *);
bool ff_vive_async_join(uint64_t, uint64_t *);
bool ff_vive_async_last_child_error(uint64_t, uint64_t *);
bool ff_vive_async_logical(uint64_t, uint64_t);
bool ff_vive_async_mutex(uint64_t, uint64_t);
bool ff_vive_async_open_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_async_peek(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_async_position(uint64_t, uint64_t *);
bool ff_vive_async_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_async_reset_ring(uint64_t);
bool ff_vive_async_ring_alloc(uint64_t, uint64_t, uint64_t);
bool ff_vive_async_ring_cursor(uint64_t, uint64_t);
bool ff_vive_async_ring_free(uint64_t);
bool ff_vive_async_seek_request(uint64_t, uint64_t);
bool ff_vive_async_seek_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_async_set_eof(uint64_t, uint64_t);
bool ff_vive_async_set_error(uint64_t, uint64_t);
bool ff_vive_async_signal(uint64_t, uint64_t);
bool ff_vive_async_snapshot(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_async_trace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_async_wait(uint64_t, uint64_t);
bool ff_vive_async_worker_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
