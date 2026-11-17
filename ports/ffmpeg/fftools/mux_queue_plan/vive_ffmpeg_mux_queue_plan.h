/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MUX_QUEUE_PLAN_H
#define VIVE_FFMPEG_MUX_QUEUE_PLAN_H
#include <stdbool.h>
#include <stdint.h>
bool ffqp_clear(uint64_t, uint64_t);
bool ffqp_count(uint64_t, uint64_t *);
bool ffqp_enc_queue(uint64_t, uint64_t, uint64_t *);
bool ffqp_encoder(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffqp_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffqp_limit(uint64_t, uint64_t, uint64_t);
bool ffqp_mux_queue(uint64_t, uint64_t, uint64_t *);
bool ffqp_packet(uint64_t, uint64_t *);
bool ffqp_stream(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffmpeg_queue_plan(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
