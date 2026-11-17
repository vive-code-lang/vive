/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HLS_APPEND_H
#define VIVE_HLS_APPEND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_hla_advance(uint64_t, uint64_t);
bool ff_vive_hla_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hla_date(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hla_dated(uint64_t, uint64_t);
bool ff_vive_hla_disc(uint64_t, uint64_t);
bool ff_vive_hla_duration(uint64_t, uint64_t);
bool ff_vive_hla_eof(uint64_t, uint64_t *);
bool ff_vive_hla_key_field(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_hla_line(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_hla_number(uint64_t, uint64_t, uint64_t);
bool ff_vive_hla_position(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hla_sequence(uint64_t, uint64_t *);
bool ff_vive_hla_set_file(uint64_t, uint64_t *);
bool ff_vive_hla_set_sequence(uint64_t, uint64_t, uint64_t);
bool ff_vive_hla_string(uint64_t);
bool ff_vive_hla_subtitle(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hla_text(uint64_t, const uint8_t *, size_t);
bool vive_hls_append_filename(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hls_append_parse(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hls_append_relative(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *, uint64_t *);
#endif
