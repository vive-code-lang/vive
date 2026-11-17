/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RKA_FORMAT_H
#define VIVE_FFMPEG_RKA_FORMAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_rka_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rka_read_header(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_rka_read_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_rka_read_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rka_index_location(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rka_time_base(uint64_t, uint64_t);
bool ff_vive_rka_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rka_format_eof(uint64_t, uint64_t *);
bool ff_vive_rka_size24(uint64_t, uint64_t *);
bool ff_vive_rka_add_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rka_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rka_tags(uint64_t);
bool ff_vive_rka_get_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rka_packet_timestamps(uint64_t, uint64_t, uint64_t);
bool ff_vive_rka_index_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
