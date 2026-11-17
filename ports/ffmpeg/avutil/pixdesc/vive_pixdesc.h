/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_PIXDESC_H
#define VIVE_AVUTIL_PIXDESC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_lines.h"

bool vive_pd_ordinal(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_pd_find(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                  uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pd_swap(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_pd_enum_name(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_pd_enum_find(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_pd_chroma_pos(uint64_t, uint64_t *, uint64_t *);
bool vive_pd_chroma_id(uint64_t, uint64_t, uint64_t *);
bool vive_pd_geometry(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_pd_known_geometry(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_pd_family(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_pd_loss(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pd_best(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pd_display(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
