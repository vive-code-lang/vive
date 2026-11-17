/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_APE_FORMAT_EXPORTS_H
#define VIVE_APE_FORMAT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ape_format_probe(const uint8_t *, size_t, uint64_t *);
bool vive_ape_packet_prefix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ape_read_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ape_read_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_apef_eof(uint64_t, uint64_t *);
bool ff_vive_apef_frame(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_apef_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_apef_packet(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_apef_payload(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_apef_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_apef_unref(uint64_t);
bool ff_vive_apef_bad_size(uint64_t, uint64_t);
bool ff_vive_apef_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_apef_index_pos(uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_apef_tell(uint64_t job, uint64_t *pos);
bool ff_vive_apef_start(uint64_t job, uint64_t junk, uint64_t version);
bool ff_vive_apef_byte(uint64_t job, uint64_t *v);
bool ff_vive_apef_word(uint64_t job, uint64_t *v);
bool ff_vive_apef_dword(uint64_t job, uint64_t *v);
bool ff_vive_apef_ended(uint64_t job, uint64_t *v);
bool ff_vive_apef_trace(uint64_t *enabled);
bool ff_vive_apef_io_size(uint64_t job, uint64_t *v);
bool ff_vive_apef_skip(uint64_t job, uint64_t bytes);
bool ff_vive_apef_md5(uint64_t job, uint64_t size);
bool ff_vive_apef_source_fields(uint64_t job, uint64_t padding, uint64_t audio, uint64_t high);
bool ff_vive_apef_lengths(uint64_t job, uint64_t descriptor, uint64_t header, uint64_t seek, uint64_t wav, uint64_t tail);
bool ff_vive_apef_fields(uint64_t job, uint64_t level, uint64_t flags, uint64_t blocks, uint64_t final, uint64_t count, uint64_t depth, uint64_t channels, uint64_t rate);
bool ff_vive_apef_geometry(uint64_t job, uint64_t first, uint64_t total, uint64_t current);
bool ff_vive_apef_table_alloc(uint64_t bytes, uint64_t *handle, uint64_t *capacity);
bool ff_vive_apef_table_attach(uint64_t job, uint64_t handle);
bool ff_vive_apef_table_take(uint64_t job, uint64_t *handle);
bool ff_vive_apef_table_release(uint64_t handle);
bool ff_vive_apef_table_ref(uint64_t job, uint64_t *handle);
bool ff_vive_apef_table_put(uint64_t handle, uint64_t i, uint64_t pos, uint64_t size, uint64_t blocks, uint64_t skip, uint64_t pts);
bool ff_vive_apef_table_get(uint64_t handle, uint64_t i, uint64_t *pos, uint64_t *size, uint64_t *blocks, uint64_t *skip, uint64_t *pts);
bool ff_vive_apef_new_stream(uint64_t job, uint64_t *handle);
bool ff_vive_apef_stream(uint64_t job, uint64_t handle, uint64_t type, uint64_t codec, uint64_t tag, uint64_t channels, uint64_t rate, uint64_t depth, uint64_t count, uint64_t duration, uint64_t start, uint64_t bits, uint64_t basis);
bool ff_vive_apef_extra(uint64_t handle, uint64_t bytes, uint64_t *status);
bool ff_vive_apef_cookie(uint64_t handle, uint64_t version, uint64_t level, uint64_t flags);
bool ff_vive_apef_add_index(uint64_t raw, uint64_t pos, uint64_t pts, uint64_t size, uint64_t distance, uint64_t flags);
bool ff_vive_apef_debug(uint64_t job);
bool ff_vive_apef_seek_mode(uint64_t job, uint64_t *mode);
bool ff_vive_apef_tags(uint64_t job);
bool ff_vive_apef_rewind(uint64_t job, uint64_t pos);
bool ff_vive_apef_log(uint64_t job, uint64_t event, uint64_t value, uint64_t other);

bool vive_ape_read_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ape_header_cookie(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_ape_close_frames(uint64_t);
#endif
