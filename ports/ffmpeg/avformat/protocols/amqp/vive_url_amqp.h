/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_EXTERNAL_RTMP_H
#define FFMPEG_VIVE_EXTERNAL_RTMP_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool ff_vive_amqp_buffered(uint64_t, uint64_t *);
bool ff_vive_amqp_close_broker(uint64_t, uint64_t, uint64_t);
bool ff_vive_amqp_envelope(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_amqp_note(uint64_t, uint64_t, uint64_t);
bool ff_vive_amqp_overflow(uint64_t, uint64_t);
bool ff_vive_amqp_prepare(uint64_t);
bool ff_vive_amqp_publish(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_amqp_session(uint64_t, uint64_t, uint64_t *);
bool ff_vive_amqp_socket_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_amqp_take(uint64_t, uint8_t *, size_t);
bool ff_vive_amqp_wait(uint64_t, uint64_t, uint64_t *);
bool vive_amqp_address(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_amqp_close(uint64_t, uint64_t, uint64_t);
bool vive_amqp_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_amqp_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_amqp_write(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
