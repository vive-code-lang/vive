/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_REGISTRY_H
#define VIVE_CODEC_REGISTRY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_creg_compare(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t *result);
bool vive_creg_find(uint64_t x0, uint64_t *result);
bool vive_creg_named(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_creg_next(uint64_t x0, uint64_t *result);
bool vive_creg_type(uint64_t x0, uint64_t *result);
bool ff_vive_creg_alias(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_creg_compare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_creg_extent(uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_creg_media(uint64_t, uint64_t *);
bool ff_vive_creg_record(uint64_t, uint64_t *, uint64_t *);
#endif
