/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MAIN_H
#define VIVE_AAC_MAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_aac_syntax_bits(uint64_t reader, uint64_t width, uint64_t *value);
bool vive_aac_main_read(uint64_t reader, uint64_t rate, uint64_t bands, uint64_t previous,
                        uint8_t *used, size_t count, uint64_t *group, uint64_t *invalid);
typedef bool ViveAACMain(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t);
extern ViveAACMain vive_aac_main_apply, vive_aac_main_apply_fixed;
#endif
