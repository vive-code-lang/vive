/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DCST1_H
#define VIVE_FFMPEG_DCST1_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define VIVE_DCST1_ABI(suffix) \
    bool vive_tx_fft_dcst1_init_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_tx_fft_dcst1_##suffix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_dcst1_sub_##suffix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_dcst1_tmp_##suffix(uint64_t, uint64_t, uint64_t *)
VIVE_DCST1_ABI(f32);
VIVE_DCST1_ABI(f64);
VIVE_DCST1_ABI(q31);
#undef VIVE_DCST1_ABI
#endif
