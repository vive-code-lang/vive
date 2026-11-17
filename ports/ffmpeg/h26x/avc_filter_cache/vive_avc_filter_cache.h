/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_FILTER_CACHE_H
#define VIVE_AVC_FILTER_CACHE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cache_inter(uint8_t *refs, size_t ref_bytes, uint8_t *mv, size_t mv_bytes, uint64_t ctx,
                          uint64_t list, uint64_t xy, uint64_t x, uint64_t y, uint64_t bstride, uint64_t slice,
                          uint64_t base, uint64_t fieldmask, uint64_t kind, uint64_t top, uint64_t topkind,
                          uint64_t left, uint64_t leftkind);
bool vive_avc_fill_cache(uint8_t *nz, size_t nz_bytes, uint64_t ctx, uint64_t xy, uint64_t y,
                         uint64_t stride, uint64_t field, uint64_t paired, uint64_t kind, uint64_t threshold,
                         uint64_t mode, uint64_t sid, uint64_t lists, uint64_t convert, uint64_t *skip);
#endif

bool vafc_kind(uint64_t ctx, uint64_t xy, uint64_t *kind);
bool vafc_qp(uint64_t ctx, uint64_t xy, uint64_t *qp);
bool vafc_cbp(uint64_t ctx, uint64_t xy, uint64_t *cbp);
bool vafc_set_cbp(uint64_t ctx, uint64_t cbp);
bool vafc_slice_id(uint64_t ctx, uint64_t xy, uint64_t *id);
bool vafc_set_neighbors(uint64_t ctx, uint64_t top, uint64_t left, uint64_t right);
bool vafc_set_types(uint64_t ctx, uint64_t top, uint64_t left, uint64_t right);
bool vafc_nnz_row(uint64_t ctx, uint64_t xy, uint64_t row, uint64_t *word);
bool vafc_block_origin(uint64_t ctx, uint64_t xy, uint64_t *origin);
bool vafc_motion_word(uint64_t ctx, uint64_t list, uint64_t index, uint64_t *word);
bool vafc_mapped_ref(uint64_t ctx, uint64_t list, uint64_t index, uint64_t slice,
                     uint64_t base, uint64_t *value);
bool vafc_motion(uint64_t ctx, uint64_t kind, uint64_t top, uint64_t left, uint64_t topkind,
                 uint64_t leftkind, uint64_t xy, uint64_t list);
#endif
