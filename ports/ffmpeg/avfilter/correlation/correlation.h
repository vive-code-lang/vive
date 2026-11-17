/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_CORRELATION_H
#define VIVE_AUDIO_CORRELATION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_correlation_row(const uint8_t *x, size_t nx, const uint8_t *y, size_t ny,
                          uint8_t *dst, size_t ndst, uint8_t *state, size_t nstate,
                          uint64_t size, uint64_t mode, uint64_t width, uint64_t big,
                          uint64_t used, uint64_t *next_used);

bool vive_correlation_open(uint64_t, uint64_t, uint64_t *);
bool vive_correlation_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_correlation_close(uint64_t);

bool vxc_downstream(uint64_t, uint64_t *);
bool vxc_stop(uint64_t, uint64_t, uint64_t);
bool vxc_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vxc_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vxc_put(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vxc_free(uint64_t);
bool vxc_set_time(uint64_t, uint64_t);
bool vxc_buffered(uint64_t, uint64_t, uint64_t *);
bool vxc_capacity(uint64_t, uint64_t, uint64_t *);
bool vxc_resize(uint64_t, uint64_t, uint64_t);
bool vxc_peek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vxc_new(uint64_t, uint64_t, uint64_t *);
bool vxc_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vxc_set_used(uint64_t, uint64_t);
bool vxc_stamp(uint64_t, uint64_t);
bool vxc_drain(uint64_t, uint64_t, uint64_t);
bool vxc_send(uint64_t, uint64_t, uint64_t *);
bool vxc_ack(uint64_t, uint64_t);
bool vxc_mark_end(uint64_t);
bool vxc_publish(uint64_t, uint64_t, uint64_t);
bool vxc_ready(uint64_t, uint64_t);
bool vxc_wanted(uint64_t, uint64_t *);
bool vxc_request(uint64_t, uint64_t);
bool vxc_create_fifo(uint64_t, uint64_t);
bool vxc_allocate_state(uint64_t);
bool vxc_free_fifo(uint64_t, uint64_t);
bool vxc_free_cache(uint64_t, uint64_t);
bool vxc_free_state(uint64_t);
#endif
