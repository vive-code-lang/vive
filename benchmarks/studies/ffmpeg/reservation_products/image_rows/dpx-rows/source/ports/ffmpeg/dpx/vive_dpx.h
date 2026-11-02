/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DPX_H
#define VIVE_DPX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dpx_write_header(uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dpx_pack_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dpx_unpack_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

