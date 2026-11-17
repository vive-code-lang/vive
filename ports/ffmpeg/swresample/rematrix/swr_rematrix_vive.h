/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SWR_REMATRIX_VIVE_H
#define SWR_REMATRIX_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swr_matrix_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_matrix_set_row(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_swr_matrix_layouts(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_matrix_limit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_matrix_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t *);
bool vive_swr_matrix_gain(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_matrix_scale(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_swr_matrix_prepare(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *);
bool vive_swr_matrix_shape(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_matrix_plan(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_swr_matrix_pack(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swr_matrix_accumulate(const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_swr_matrix_store(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_swr_matrix_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t);
bool vive_swr_matrix_pair(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_swr_lrintf(uint64_t, uint64_t *);
bool ff_vive_swr_share(uint64_t, uint64_t);
bool ff_vive_swr_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_swr_route(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_swr_silence(uint64_t, uint64_t);
bool ff_vive_swr_copy(uint64_t, uint64_t);
bool ff_vive_swr_link(uint64_t, uint64_t);
bool ff_vive_swr_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t);
bool ff_vive_swr_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
