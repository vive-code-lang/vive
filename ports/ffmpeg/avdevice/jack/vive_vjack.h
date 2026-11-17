/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VJACK_H
#define VIVE_VJACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vjack_activate(uint64_t, uint64_t *);
bool ff_vjack_available(uint64_t, uint64_t *);
bool ff_vjack_callbacks(uint64_t, uint64_t *);
bool ff_vjack_canceled(uint64_t);
bool ff_vjack_channel(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vjack_client(uint64_t, uint64_t *);
bool ff_vjack_describe(uint64_t, uint64_t);
bool ff_vjack_destroy(uint64_t);
bool ff_vjack_dimensions(uint64_t, uint64_t *, uint64_t *);
bool ff_vjack_discard(uint64_t);
bool ff_vjack_fifo(uint64_t, uint64_t, uint64_t *);
bool ff_vjack_filter(uint64_t, uint64_t *);
bool ff_vjack_finish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vjack_lost(uint64_t);
bool ff_vjack_move(uint64_t, uint64_t, uint64_t *);
bool ff_vjack_new(uint64_t, uint64_t, uint64_t *);
bool ff_vjack_port(uint64_t, uint64_t, uint64_t *);
bool ff_vjack_ports(uint64_t, uint64_t *, uint64_t *);
bool ff_vjack_ready(uint64_t, uint64_t *, uint64_t *);
bool ff_vjack_reset_clock(uint64_t);
bool ff_vjack_sem(uint64_t, uint64_t *);
bool ff_vjack_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vjack_signal_xrun(uint64_t);
bool ff_vjack_slot(uint64_t, uint64_t *);
bool ff_vjack_stream(uint64_t, uint64_t *);
bool ff_vjack_take(uint64_t);
bool ff_vjack_tick(uint64_t, uint64_t, uint64_t *);
bool ff_vjack_wait(uint64_t, uint64_t *);
bool vive_jack_channel(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_jack_close(uint64_t x0, uint64_t *result);
bool vive_jack_cycle_bytes(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_jack_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_jack_process(uint64_t x0, uint64_t x1);
bool vive_jack_read(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_jack_shutdown(uint64_t x0);
bool vive_jack_xrun(uint64_t x0, uint64_t *result);
#endif
