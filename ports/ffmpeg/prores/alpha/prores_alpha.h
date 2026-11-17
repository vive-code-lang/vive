/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_ALPHA_H
#define VIVE_PRORES_ALPHA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_prores_alpha_unpack(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_alpha_store(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_prores_alpha_needed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_alpha_rows(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_alpha_relation(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
