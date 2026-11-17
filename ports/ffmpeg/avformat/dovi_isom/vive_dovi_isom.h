/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ISOM_H
#define VIVE_DOVI_ISOM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_dovi_isom_tag(uint64_t, uint64_t, uint64_t *);
bool vive_dovi_isom_read(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_isom_write(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
