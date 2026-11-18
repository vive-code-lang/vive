/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DCT23_H
#define VIVE_FFMPEG_DCT23_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define VIVE_DCT23_ABI(suffix) \
    bool vive_tx_fft_dct23_init_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_fft_dct23_table_##suffix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t); \
    bool vive_tx_fft_dct23_pre_##suffix(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_fft_dct23_post_##suffix(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t); \
    bool vive_dct23_child_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_dct23_tablemem_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
VIVE_DCT23_ABI(f32);
VIVE_DCT23_ABI(f64);
VIVE_DCT23_ABI(q31);
#undef VIVE_DCT23_ABI
#endif
