/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_RDFT_H
#define VIVE_AVUTIL_RDFT_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#define VIVE_RDFT_DECLARE(kind) \
 bool vive_tx_fft_rdft_init_##kind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
 bool vive_tx_fft_rdft_table_##kind(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
 bool vive_tx_fft_rdft_##kind(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
 bool vive_rdft_child_##kind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
 bool vive_rdft_tablemem_##kind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
VIVE_RDFT_DECLARE(f32);
VIVE_RDFT_DECLARE(f64);
VIVE_RDFT_DECLARE(q31);
#undef VIVE_RDFT_DECLARE
#endif
