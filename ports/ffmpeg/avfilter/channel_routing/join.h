/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_JOIN_H
#define VIVE_FFMPEG_JOIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vjn_output_id(uint64_t ctx, uint64_t index, uint64_t *channel);
bool vjn_resolve(uint64_t ctx, const uint8_t *text, size_t length, uint64_t at, uint64_t output, uint64_t *channel);
bool vjn_error(uint64_t h, uint64_t error, uint64_t at, uint64_t arg);
bool vjn_pad(uint64_t ctx, uint64_t index, uint64_t *code);
bool vjn_input_width(uint64_t ctx, uint64_t stream, uint64_t *width);
bool vjn_channel_id(uint64_t ctx, uint64_t stream, uint64_t index, uint64_t *id);
bool vjn_channel_index(uint64_t ctx, uint64_t stream, uint64_t id, uint64_t *index);
bool vjn_trace(uint64_t h, uint64_t part, uint64_t i, uint64_t stream, uint64_t index);
bool vjn_output_layout(uint64_t h, uint64_t *code);
bool vjn_input_layout(uint64_t h, uint64_t i, uint64_t *code);
bool vjn_planar_formats(uint64_t h, uint64_t *code);
bool vjn_clear_input(uint64_t ctx, uint64_t i);
bool vjn_free_state(uint64_t ctx);
bool vjn_sample_count(uint64_t ctx, uint64_t i, uint64_t *present, uint64_t *samples);
bool vjn_frame(uint64_t ctx, uint64_t *raw);
bool vjn_plane_storage(uint64_t raw, uint64_t count);
bool vjn_point_plane(uint64_t ctx, uint64_t raw, uint64_t slot, uint64_t stream, uint64_t index,
                     uint64_t *stride, uint64_t *reference, uint64_t *key);
bool vjn_buffer_key(uint64_t ctx, uint64_t i, uint64_t *key);
bool vjn_keep(uint64_t ctx, uint64_t i, uint64_t ref);
bool vjn_ref_storage(uint64_t raw, uint64_t count);
bool vjn_retain(uint64_t ctx, uint64_t raw, uint64_t i);
bool vjn_configure_frame(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t stride, uint64_t *code);
bool vjn_publish(uint64_t ctx, uint64_t raw, uint64_t *code);
bool vjn_free_frame(uint64_t raw);
bool vjn_queued(uint64_t ctx, uint64_t i, uint64_t *n);
bool vjn_finish(uint64_t ctx);
bool vjn_back_status(uint64_t ctx, uint64_t *code);
bool vjn_stop_input(uint64_t ctx, uint64_t i, uint64_t code);
bool vjn_consume(uint64_t h, uint64_t i, uint64_t samples, uint64_t *code);
bool vjn_ack(uint64_t ctx, uint64_t i, uint64_t *code);
bool vjn_mark_end(uint64_t ctx);
bool vjn_wanted(uint64_t ctx, uint64_t *yes);
bool vjn_request(uint64_t ctx, uint64_t i);

bool vive_join_init(uint64_t ctx, uint8_t *map, size_t map_size, uint8_t *routes, size_t route_size,
                    uint64_t inputs, uint64_t outputs, uint64_t long_bits, uint64_t invalid, uint64_t *code);
bool vive_join_config(uint64_t ctx, uint8_t *routes, size_t route_size, uint8_t *pool, size_t pool_size,
                      uint64_t inputs, uint64_t outputs, uint64_t invalid, uint64_t *code);
bool vive_join_formats(uint64_t config, uint64_t inputs, uint64_t *code);
bool vive_join_activate(uint64_t ctx, const uint8_t *routes, size_t route_size, uint64_t inputs,
                        uint64_t outputs, uint64_t capacity, uint64_t eof, uint64_t eof_code,
                        uint64_t oom, uint64_t invalid, uint64_t *code);
bool vive_join_uninit(uint64_t ctx, uint64_t inputs);
#endif
