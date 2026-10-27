/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_LACING_H
#define VIVE_OGG_LACING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ogg_lace_table(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ogg_lace_span(const uint8_t *, size_t, uint64_t, uint64_t *,
                        uint64_t *, uint64_t *);
#endif
