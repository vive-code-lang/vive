/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HLS_PLAYLIST_H
#define VIVE_HLS_PLAYLIST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_hls_clock_fields(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hls_clock_text(uint64_t, uint64_t, uint64_t);
bool ff_vive_hls_log_bandwidth(uint64_t);
bool ff_vive_hls_log_sequence(uint64_t);
bool ff_vive_hls_nonempty(uint64_t, uint64_t *);
bool ff_vive_hls_number(uint64_t, uint64_t, uint64_t);
bool ff_vive_hls_offset(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hls_put(uint64_t, const uint8_t *, size_t);
bool ff_vive_hls_real(uint64_t, uint64_t);
bool ff_vive_hls_set_epoch(uint64_t, uint64_t);
bool ff_vive_hls_string(uint64_t, uint64_t);
bool vive_hls_write_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hls_write_endlist(uint64_t);
bool vive_hls_write_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hls_write_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hls_write_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hls_write_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hls_write_subtitle(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hls_write_version(uint64_t, uint64_t);
#endif
