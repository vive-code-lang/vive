/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_DYNAMICS_H
#define VIVE_AUDIO_DYNAMICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dynamics_open(uint64_t, uint64_t, uint64_t *);
bool vive_dynamics_close(uint64_t);
bool vive_dynamics_activate(uint64_t, uint64_t, uint64_t *);
bool vive_dynamics_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dynamics_prepare(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dynamics_process(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vdy_downstream(uint64_t, uint64_t *);
bool vdy_stop(uint64_t, uint64_t, uint64_t);
bool vdy_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdy_enqueue(uint64_t, uint64_t, uint64_t);
bool vdy_buffered(uint64_t, uint64_t, uint64_t *);
bool vdy_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdy_read(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdy_copy_props(uint64_t, uint64_t);
bool vdy_time_step(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdy_stamp(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdy_render(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdy_free(uint64_t);
bool vdy_send(uint64_t, uint64_t, uint64_t *);
bool vdy_ack(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdy_publish(uint64_t, uint64_t, uint64_t);
bool vdy_wanted(uint64_t, uint64_t *);
bool vdy_request(uint64_t, uint64_t);
bool vdy_new_fifo(uint64_t, uint64_t, uint64_t *);
bool vdy_free_fifo(uint64_t, uint64_t);
#endif
