/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CAF_MUX_ABI_H
#define VIVE_FFMPEG_CAF_MUX_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_caf_mux_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_caf_mux_header(uint64_t, uint64_t, uint64_t *);
bool vive_caf_mux_packet(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_caf_mux_trailer(uint64_t);
bool vive_caf_mux_deinit(uint64_t);

bool ff_vive_caf_mux_stream(uint64_t job, uint64_t *codec, uint64_t *tag, uint64_t *rate,
                            uint64_t *channels, uint64_t *alignment, uint64_t *frames);
bool ff_vive_caf_mux_seekable(uint64_t job, uint64_t *yes);
bool ff_vive_caf_mux_bits(uint64_t codec, uint64_t *depth);
bool ff_vive_caf_mux_channel_order(uint64_t job, uint64_t *native);
bool ff_vive_caf_mux_write_channel(uint64_t job);
bool ff_vive_caf_mux_extra_size(uint64_t job, uint64_t *length);
bool ff_vive_caf_mux_write_extra(uint64_t job);
bool ff_vive_caf_mux_error(uint64_t job, uint64_t reason);
bool ff_vive_caf_mux_set_frames(uint64_t job, uint64_t frames);
bool ff_vive_caf_mux_set_data(uint64_t job, uint64_t offset);
bool ff_vive_caf_mux_packet_state(uint64_t job, uint64_t *align, uint64_t *frames, uint64_t *used,
                                  uint64_t *ticks);
bool ff_vive_caf_mux_grow(uint64_t job, uint64_t minimum, uint64_t *success);
bool ff_vive_caf_mux_append(uint64_t job, const uint8_t *src, size_t len, uint64_t at, uint64_t next);
bool ff_vive_caf_mux_set_duration(uint64_t job, uint64_t ticks);
bool ff_vive_caf_mux_emit_packet(uint64_t job);
bool ff_vive_caf_mux_finish_state(uint64_t job, uint64_t *align, uint64_t *frames, uint64_t *used,
                                  uint64_t *ticks, uint64_t *data, uint64_t *count, uint64_t *priming);
bool ff_vive_caf_mux_emit_table(uint64_t job);
bool ff_vive_caf_mux_free_table(uint64_t job);
bool ff_vive_caf_mux_creation_time(uint64_t job);
bool ff_vive_caf_mux_count_meta(uint64_t job, uint64_t *count);
bool ff_vive_caf_mux_next_meta(uint64_t job, uint64_t previous, uint64_t *entry);
bool ff_vive_caf_mux_meta_lengths(uint64_t handle, uint64_t *key, uint64_t *value);
bool ff_vive_caf_mux_write_text(uint64_t job, uint64_t handle, uint64_t value);
bool ff_vive_caf_mux_put8(uint64_t job, uint64_t value);
bool ff_vive_caf_mux_put16(uint64_t job, uint64_t value);
bool ff_vive_caf_mux_put32(uint64_t job, uint64_t value);
bool ff_vive_caf_mux_put64(uint64_t job, uint64_t value);
bool ff_vive_caf_mux_fourcc(uint64_t job, uint64_t value);
bool ff_vive_caf_mux_blob(uint64_t job, const uint8_t *src, size_t len);
bool ff_vive_caf_mux_tell(uint64_t job, uint64_t *offset);
bool ff_vive_caf_mux_seek(uint64_t job, uint64_t offset);
#endif
