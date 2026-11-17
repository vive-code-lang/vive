/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_COMPAND_H
#define VIVE_FFMPEG_COMPAND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "compand/multi/multi.h"

bool vive_compand_curve(uint64_t ctx, const uint8_t *text, size_t text_size, uint8_t *nodes, size_t nodes_size,
                        uint64_t knee, uint64_t gain, uint64_t delimiter, uint64_t *min_in, uint64_t *min_out,
                        uint64_t *error);
bool vive_compand_items(const uint8_t *text, size_t text_size, uint64_t delimiter, uint64_t *count);
bool vive_compand_config(uint64_t ctx, const uint8_t *points, size_t points_size, uint64_t channels,
                         uint64_t invalid, uint64_t oom, uint64_t *status);
bool vive_compand_settings(uint64_t ctx, const uint8_t *attacks, size_t attacks_size, const uint8_t *decays,
                           size_t decays_size, const uint8_t *points, size_t points_size, uint8_t *states,
                           size_t states_size, uint8_t *nodes, size_t nodes_size, uint64_t channels,
                           uint64_t rate, uint64_t knee, uint64_t gain, uint64_t initial, uint64_t delay,
                           uint64_t invalid, uint64_t oom, uint64_t *min_in, uint64_t *min_out, uint64_t *hold,
                           uint64_t *code);
bool vive_compand_row(const uint8_t *source, size_t source_size, uint8_t *dest, size_t dest_size,
                      uint8_t *ring, size_t ring_size, uint8_t *channel, size_t channel_size,
                      const uint8_t *nodes, size_t nodes_size, uint64_t min_in, uint64_t min_out,
                      uint64_t skip, uint64_t pos, uint64_t big);
bool vive_compand_drain_row(const uint8_t *ring, size_t ring_size, uint8_t *dest, size_t dest_size,
                            const uint8_t *nodes, size_t nodes_size, const uint8_t *channel,
                            size_t channel_size, uint64_t min_in, uint64_t min_out, uint64_t pos,
                            uint64_t big);
bool vive_compand_init(uint8_t *timing, size_t timing_size, uint64_t missing);
bool vive_compand_frame(uint64_t ctx, uint8_t *timing, size_t timing_size, uint64_t input, uint64_t writable,
                        uint64_t count, uint64_t channels, uint64_t rate, uint64_t pts, uint64_t num,
                        uint64_t den, uint64_t delay, uint64_t missing, uint64_t oom, uint64_t *code);
bool vive_compand_request(uint64_t ctx, uint8_t *timing, size_t timing_size, uint64_t channels, uint64_t rate,
                          uint64_t num, uint64_t den, uint64_t disabled, uint64_t delay, uint64_t eof,
                          uint64_t oom, uint64_t *code);
bool vive_compand_uninit(uint64_t ctx);

bool vcp_curve_error(uint64_t, uint64_t);
bool vcp_curve_point(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcp_delay_buffer(uint64_t, uint64_t);
bool vcp_drain_channel(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcp_frame_alloc(uint64_t, uint64_t, uint64_t *);
bool vcp_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vcp_properties(uint64_t, uint64_t, uint64_t *);
bool vcp_release(uint64_t);
bool vcp_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcp_request(uint64_t, uint64_t *);
bool vcp_reset(uint64_t);
bool vcp_scan_token(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vcp_send(uint64_t, uint64_t, uint64_t *);
bool vcp_stamp(uint64_t, uint64_t);
bool vcp_tables(uint64_t, uint64_t, uint64_t);
bool vcp_with_tables(uint64_t, uint64_t *);
#endif
