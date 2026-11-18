/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAV_BEXT_ABI_H
#define VIVE_WAV_BEXT_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_wb_start(uint64_t, uint64_t *);
bool ff_vive_wb_end(uint64_t, uint64_t);
bool ff_vive_wb_lookup(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_wb_bytes(uint64_t, const uint8_t *, size_t);
bool ff_vive_wb_fill(uint64_t, uint64_t);
bool ff_vive_wb_le64(uint64_t, uint64_t);
bool ff_vive_wb_le16(uint64_t, uint64_t);
bool ff_vive_wb_be64(uint64_t, uint64_t);
bool ff_vive_wb_range(uint64_t);
bool vive_wav_bext_value(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
#endif
