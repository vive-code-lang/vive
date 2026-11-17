/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PULSE_H
#define VIVE_PULSE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_pul_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_pul_discard(uint64_t);
bool ff_pul_drop(uint64_t, uint64_t *);
bool ff_pul_flush(uint64_t, uint64_t *);
bool ff_pul_in_clock(uint64_t, uint64_t *);
bool ff_pul_in_good(uint64_t, uint64_t *);
bool ff_pul_in_lock(uint64_t, uint64_t *);
bool ff_pul_in_unlock(uint64_t);
bool ff_pul_in_wait(uint64_t);
bool ff_pul_new(uint64_t, uint64_t, uint64_t *);
bool ff_pul_out_clock(uint64_t, uint64_t);
bool ff_pul_out_clock_data(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_pul_out_live(uint64_t, uint64_t *);
bool ff_pul_out_lock(uint64_t, uint64_t *, uint64_t *);
bool ff_pul_out_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_pul_out_unlock(uint64_t);
bool ff_pul_out_wait(uint64_t);
bool ff_pul_peek(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_pul_planar(uint64_t, uint64_t, uint64_t *);
bool ff_pul_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_pul_send(uint64_t, uint64_t, uint64_t *);
bool ff_pul_space(uint64_t, uint64_t *);
bool ff_pul_uncoded(uint64_t, uint64_t, uint64_t *);
bool ff_pul_writable(uint64_t, uint64_t);
bool vive_pulse_capture_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_pulse_fragment(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_pulse_play_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_pulse_play_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_pulse_play_time(uint64_t x0, uint64_t *result0, uint64_t *result1);
#endif
