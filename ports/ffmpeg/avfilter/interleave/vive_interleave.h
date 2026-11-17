/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_INTERLEAVE_H
#define VIVE_AVFILTER_INTERLEAVE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_interleave_before(uint64_t candidate, uint64_t previous, uint64_t *yes);
bool vive_interleave_init(uint64_t ctx, uint64_t count, uint64_t kind, uint64_t video, uint64_t nomem, uint64_t *result);
bool vive_interleave_config(uint64_t job, uint64_t count, uint64_t kind, uint64_t video, uint64_t ticks, uint64_t invalid, uint64_t *result);
bool vive_interleave_activate(uint64_t ctx, uint64_t count, uint64_t mode, uint64_t ticks, uint64_t eof, uint64_t invalid, uint64_t idle, uint64_t *result);
bool ff_vive_inter_name(uint64_t i, uint64_t *name);
bool ff_vive_inter_add_video(uint64_t raw, uint64_t name, uint64_t *ret);
bool ff_vive_inter_add_audio(uint64_t raw, uint64_t name, uint64_t *ret);
bool ff_vive_inter_clock(uint64_t raw, uint64_t num, uint64_t den);
bool ff_vive_inter_master(uint64_t raw, uint64_t i, uint64_t frame_num, uint64_t frame_den);
bool ff_vive_inter_geometry(uint64_t raw, uint64_t i, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den);
bool ff_vive_inter_mismatch(uint64_t raw, uint64_t i);
bool ff_vive_inter_status(uint64_t raw, uint64_t *status);
bool ff_vive_inter_set_input(uint64_t raw, uint64_t i, uint64_t code);
bool ff_vive_inter_ack(uint64_t raw, uint64_t i, uint64_t *ret);
bool ff_vive_inter_finish(uint64_t raw, uint64_t code);
bool ff_vive_inter_queued(uint64_t raw, uint64_t i, uint64_t *count);
bool ff_vive_inter_peek(uint64_t raw, uint64_t i, uint64_t *pts);
bool ff_vive_inter_rescale(uint64_t raw, uint64_t i, uint64_t pts, uint64_t num, uint64_t den, uint64_t *normalized);
bool ff_vive_inter_warning(uint64_t raw);
bool ff_vive_inter_take(uint64_t raw, uint64_t i, uint64_t *owner, uint64_t *result);
bool ff_vive_inter_duration(uint64_t owner, uint64_t *duration);
bool ff_vive_inter_send(uint64_t raw, uint64_t owner, uint64_t pts, uint64_t duration, uint64_t num, uint64_t den, uint64_t *ret);
bool ff_vive_inter_release(uint64_t owner);
bool ff_vive_inter_wanted(uint64_t raw, uint64_t *yes);
bool ff_vive_inter_input_status(uint64_t raw, uint64_t i, uint64_t *status);
bool ff_vive_inter_request(uint64_t raw, uint64_t i);
bool ff_vive_inter_ready(uint64_t raw, uint64_t priority);
#endif
