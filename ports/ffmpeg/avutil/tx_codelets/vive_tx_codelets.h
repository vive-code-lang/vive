/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_CODELETS_H
#define VIVE_TX_CODELETS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tx_fft_flatten(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
#include "vive_dcst1.h"
#include "vive_dct23.h"
#include "vive_rdft.h"

bool vive_tx_fft_gather(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_fft_cycles(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t);

#define VIVE_TX_CODELETS(suffix) \
    bool vive_tx_fft_init_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_plan_clear_##suffix(uint64_t); \
    bool vive_tx_plan_child_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_plan_allocate_##suffix(uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_plan_map_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_plan_decompose_##suffix(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *); \
    bool vive_tx_plan_sizes_##suffix(uint64_t, uint64_t *, uint64_t *, uint64_t *); \
    bool vive_tx_plan_flatten_##suffix(uint64_t, uint64_t); \
    bool vive_tx_fft_pow2_##suffix(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, \
                                   uint64_t, uint64_t); \
    bool vive_tx_fft_direct_##suffix(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, \
                                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_fft_exp_##suffix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_fft_table_##suffix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_fft_tables_##suffix(uint64_t); \
    bool vive_tx_table_once_##suffix(uint64_t, uint64_t); \
    bool vive_tx_fft_permute_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_fft_pfa_##suffix(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, \
                                  uint64_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_gather_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_cycles_##suffix(uint64_t); \
    bool vive_tx_child_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
VIVE_TX_CODELETS(f32);
VIVE_TX_CODELETS(f64);
VIVE_TX_CODELETS(q31);
#undef VIVE_TX_CODELETS
#endif
