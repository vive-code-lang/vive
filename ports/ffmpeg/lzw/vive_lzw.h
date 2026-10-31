/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LZW_H
#define VIVE_LZW_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_lzw_decode_init(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_lzw_encode_init(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
