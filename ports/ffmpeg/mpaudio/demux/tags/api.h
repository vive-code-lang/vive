/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_DEMUX_TAG_API_H
#define VIVE_MPA_DEMUX_TAG_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mpa_demux_vbr_tags(uint64_t writer, uint64_t job, uint64_t base, uint8_t *header, size_t header_size,
                             uint8_t *version, size_t version_size, uint64_t *status);

bool ff_vive_mpa_tag_begin(uint64_t job);
bool ff_vive_mpa_tag_checksum(uint64_t job, uint64_t *crc);
bool ff_vive_mpa_tag_byte(uint64_t job, uint64_t *value);
bool ff_vive_mpa_tag_word(uint64_t job, uint64_t *value);
bool ff_vive_mpa_tag_triple(uint64_t job, uint64_t *value);
bool ff_vive_mpa_tag_dword(uint64_t job, uint64_t *value);
bool ff_vive_mpa_tag_read(uint64_t job, uint8_t *dst, size_t size);
bool ff_vive_mpa_tag_skip(uint64_t job, uint64_t bytes);
bool ff_vive_mpa_tag_seek(uint64_t job, uint64_t pos);
bool ff_vive_mpa_tag_size(uint64_t job, uint64_t *size);
bool ff_vive_mpa_tag_tell(uint64_t job, uint64_t *pos);
bool ff_vive_mpa_tag_scale(uint64_t value, uint64_t num, uint64_t den, uint64_t *scaled);
bool ff_vive_mpa_tag_ticks(uint64_t job, uint64_t value, uint64_t num, uint64_t den, uint64_t *ticks);
bool ff_vive_mpa_tag_index(uint64_t job, uint64_t pos, uint64_t ticks);
bool ff_vive_mpa_tag_toc_option(uint64_t job, uint64_t *use, uint64_t *fast);
bool ff_vive_mpa_tag_has_toc(uint64_t job);
bool ff_vive_mpa_tag_cbr(uint64_t job, uint64_t cbr);
bool ff_vive_mpa_tag_counts(uint64_t job, uint64_t frames, uint64_t bytes);
bool ff_vive_mpa_tag_frame_duration(uint64_t job, uint64_t duration);
bool ff_vive_mpa_tag_delay(uint64_t job, uint64_t lead, uint64_t tail, uint64_t skip);
bool ff_vive_mpa_tag_discard(uint64_t job, uint64_t first, uint64_t last);
bool ff_vive_mpa_tag_start_time(uint64_t job, uint64_t *start);
bool ff_vive_mpa_tag_start(uint64_t job, uint64_t start);
bool ff_vive_mpa_tag_warn(uint64_t job, uint64_t reason);
bool ff_vive_mpa_tag_log_delay(uint64_t job, uint64_t lead, uint64_t tail);
bool ff_vive_mpa_tag_metadata(uint64_t job, uint64_t track, uint64_t peak, uint64_t album,
                              const uint8_t *version, size_t size);
bool ff_vive_mpa_tag_padding(uint64_t job, uint64_t *lead, uint64_t *tail);
bool ff_vive_mpa_tag_duration(uint64_t job, uint64_t duration);
bool ff_vive_mpa_tag_bitrate(uint64_t job, uint64_t bitrate);
#endif
