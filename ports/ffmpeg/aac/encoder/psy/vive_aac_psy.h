/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PSY_H
#define VIVE_AAC_PSY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aac_psy_init(uint64_t, uint64_t *);
bool vive_aac_psy_end(uint64_t);
bool vive_aac_psy_analyze(uint64_t);
bool vive_aac_psy_window(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psy_threshold(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psy_reduction(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
