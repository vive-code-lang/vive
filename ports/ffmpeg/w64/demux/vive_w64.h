/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_W64_H
#define VIVE_W64_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_w64_prefix.h"

enum { VIVE_W64_RIFF = 1, VIVE_W64_WAVE = 2 };

bool vive_w64_guid(const uint8_t *src, size_t len, uint64_t *kind);
bool vive_w64_probe(const uint8_t *src, size_t len, uint64_t strength, uint64_t *score);
bool vive_w64_riff_size(uint64_t size);
bool vive_w64_read_chunks(uint64_t context, uint64_t format, uint64_t io, uint64_t key,
                          uint64_t max_channels, uint64_t invalid, uint64_t no_data, uint64_t *status);
bool ff_vive_w64_next_guid(uint64_t context, uint64_t *complete, uint64_t *head, uint64_t *tail);
bool ff_vive_w64_read64(uint64_t io, uint64_t *value);
bool ff_vive_w64_seekable(uint64_t io, uint64_t *value);
bool ff_vive_w64_format_header(uint64_t context, uint64_t bytes, uint64_t *status);
bool ff_vive_w64_format_fields(uint64_t context, uint64_t *align, uint64_t *channels, uint64_t *bits);
bool ff_vive_w64_warn_align(uint64_t context, uint64_t previous);
bool ff_vive_w64_put_align(uint64_t context, uint64_t value);
bool ff_vive_w64_publish_pts(uint64_t context);
bool ff_vive_w64_duration(uint64_t context, uint64_t *duration);
bool ff_vive_w64_put_duration(uint64_t context, uint64_t duration);
bool ff_vive_w64_data_end(uint64_t context, uint64_t position);
bool ff_vive_w64_unknown(uint64_t context);
bool ff_vive_w64_wav_metadata(uint64_t context);
bool ff_vive_w64_info_metadata(uint64_t context);
bool ff_vive_w64_stream_probe(uint64_t context);
bool ff_vive_w64_raw_parse(uint64_t context);
bool ff_vive_w64_seek_data(uint64_t io, uint64_t at);
bool ff_vive_w64_spdif(uint64_t context);
bool ff_vive_w64_max_size(uint64_t context);
bool ff_vive_w64_summary_filesize(uint64_t context, uint64_t *size);
bool ff_vive_w64_summary_position(uint64_t io, uint64_t *position);
bool ff_vive_w64_summary_word(uint64_t io, uint64_t *value);
bool ff_vive_w64_summary_eof(uint64_t io, uint64_t *ended);
bool ff_vive_w64_summary_key(uint64_t io, uint64_t key);
bool ff_vive_w64_summary_skip(uint64_t io, uint64_t size);

bool ff_vive_w64_read_text(uint64_t io, uint64_t size, uint64_t *ptr, uint64_t *status);
bool ff_vive_w64_release_text(uint64_t ptr);
bool ff_vive_w64_store_text(uint64_t context, uint64_t key, uint64_t ptr);
#endif
