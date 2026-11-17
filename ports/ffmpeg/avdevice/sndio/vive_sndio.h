/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNDIO_H
#define VIVE_SNDIO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_sio_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_sio_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_sio_capacity(uint64_t, uint64_t *, uint64_t *);
bool ff_sio_commit(uint64_t, uint64_t);
bool ff_sio_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_sio_consumed(uint64_t, uint64_t, uint64_t);
bool ff_sio_describe(uint64_t, uint64_t);
bool ff_sio_detach(uint64_t);
bool ff_sio_drop(uint64_t);
bool ff_sio_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_sio_params(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_sio_play_close(uint64_t);
bool ff_sio_play_connect(uint64_t, uint64_t *);
bool ff_sio_positions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_sio_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_sio_read(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_sio_record_close(uint64_t);
bool ff_sio_record_connect(uint64_t, uint64_t *);
bool ff_sio_release(uint64_t);
bool ff_sio_start(uint64_t, uint64_t *);
bool ff_sio_store(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_sio_stream(uint64_t, uint64_t *);
bool ff_sio_write(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sndio_advance(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_sndio_block(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_sndio_close(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_sndio_input_close(uint64_t x0, uint64_t *result);
bool vive_sndio_input_open(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_sndio_input_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_sndio_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_sndio_output_close(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_sndio_output_open(uint64_t x0, uint64_t *result);
bool vive_sndio_output_packet(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
#endif
