/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_MACROBLOCK_H
#define VIVE_RV34_MACROBLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_mb_header(uint64_t job, uint8_t *, size_t, uint64_t stride, uint64_t intra,
                         uint64_t third, uint64_t picture, uint64_t *cbp);
bool vive_rv34_mb_neighbors(const uint8_t *, size_t, uint8_t *, size_t, uint64_t x, uint64_t y,
                            uint64_t width, uint64_t stride, uint64_t sx, uint64_t sy, uint64_t big);
bool vive_rv34_mb_edges(const uint8_t *, size_t, uint8_t *, size_t, uint64_t origin, uint64_t x,
                        uint64_t y, uint64_t bstride, uint64_t stride, uint64_t first,
                        uint64_t third, uint64_t big, uint64_t *mask);
bool vive_rv34_reconstruct(uint64_t job, const uint8_t *, size_t, uint8_t *, size_t, uint64_t pitch,
                           uint64_t quant, uint64_t dc, uint64_t mask, uint64_t first,
                           uint64_t chroma, uint64_t intra, uint64_t large, uint64_t big);
bool vive_rv34_macroblock(uint64_t job, uint64_t intra, uint64_t *result);
#endif
bool ff_vive_rvmb_axes(uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_block_dc(uint64_t, uint64_t *);
bool ff_vive_rvmb_book(uint64_t, uint64_t);
bool ff_vive_rvmb_cbp(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_coefficients(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_dc_add(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_dquant(uint64_t);
bool ff_vive_rvmb_edge_mask(uint64_t, uint64_t *);
bool ff_vive_rvmb_full_add(uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_grouped_dc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_header(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_inverse(uint64_t, uint64_t);
bool ff_vive_rvmb_modes(uint64_t, uint64_t *);
bool ff_vive_rvmb_neighbors(uint64_t);
bool ff_vive_rvmb_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_publish_type(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_read_field(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_read_type(uint64_t, uint64_t *);
bool ff_vive_rvmb_reconstruct(uint64_t, uint64_t, uint64_t);
bool ff_vive_rvmb_record(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rvmb_set_dc(uint64_t, uint64_t);
bool ff_vive_rvmb_vectors(uint64_t, uint64_t, uint64_t *);
#endif
