/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_SIDE_MAP_H
#define VIVE_CODEC_SIDE_MAP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_csm_convert(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_csm_image(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result);
bool ff_vive_csm_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_csm_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_csm_count(uint64_t *);
bool ff_vive_csm_discard(uint64_t);
bool ff_vive_csm_errors(uint64_t *, uint64_t *);
bool ff_vive_csm_limits(uint64_t *, uint64_t *);
bool ff_vive_csm_mapping(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_csm_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_csm_source(uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
