/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTRA_MODES_H
#define VIVE_VVC_INTRA_MODES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vvc_intra_mip_size(uint64_t w, uint64_t h, uint64_t *out);
bool vive_vvc_intra_reference_filter(uint64_t mode, uint64_t *out);
bool vive_vvc_intra_angle(uint64_t mode, uint64_t *out);
bool vive_vvc_intra_inv_angle(uint64_t step, uint64_t *out);
bool vive_vvc_intra_nscale(uint64_t w, uint64_t h, uint64_t mode, uint64_t *out);
bool vive_vvc_intra_pdpc(uint64_t w, uint64_t h, uint64_t bdpcm, uint64_t mode, uint64_t ref, uint64_t *out);
bool vive_vvc_intra_wide(uint64_t block_w, uint64_t block_h, uint64_t tb_w, uint64_t tb_h,
                         uint64_t split, uint64_t chroma, uint64_t mode, uint64_t *out);
bool vive_vvc_intra_available(const uint8_t *areas, size_t bytes, uint64_t top,
                              uint64_t along, uint64_t across, uint64_t target, uint64_t ctb,
                              uint64_t along_shift, uint64_t across_shift, uint64_t cu, uint64_t picture,
                              uint64_t tile, uint64_t available, uint64_t wpp, uint64_t big, uint64_t *out);
#endif
