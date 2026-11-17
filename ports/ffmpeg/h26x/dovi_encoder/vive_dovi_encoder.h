/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_H
#define VIVE_DOVI_ENCODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_dovi_encode_level(uint64_t, uint64_t, uint64_t *);
bool vive_dovi_encode_configure(uint64_t, uint64_t *);
bool vive_dovi_encode_generate(uint64_t, uint64_t *);
bool vive_dovi_encode_mapping(uint64_t, uint64_t, uint64_t);
bool vive_dovi_encode_mapping_budget(uint64_t, uint64_t *);
bool vive_dovi_encode_extension(uint64_t, uint64_t, uint64_t);
bool vive_dovi_encode_color(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dovi_encode_q2den(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_encode_wrap(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_encode_escape(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
#endif
