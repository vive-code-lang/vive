/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_FILM_GRAIN_H
#define VIVE_AVUTIL_FILM_GRAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_film_grain_select(uint64_t job, uint64_t *index);
bool vive_film_grain_defaults(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_grain_frame(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_grain_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
