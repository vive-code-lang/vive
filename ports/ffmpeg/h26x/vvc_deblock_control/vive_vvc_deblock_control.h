/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DEBLOCK_CONTROL_H
#define VIVE_VVC_DEBLOCK_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_deblock_ctu(uint64_t job, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                          uint64_t ctb, uint64_t vertical, uint64_t chroma);

bool vive_vvc_deblock_thresholds(uint64_t qp, uint64_t strength, uint64_t tc_offset,
                                 uint64_t beta_offset, uint64_t *beta, uint64_t *tc);

bool vive_vvc_deblock_plane(uint8_t *edge, size_t edge_bytes, const uint8_t *strength,
                            size_t strength_bytes, const uint8_t *qps, size_t qps_bytes,
                            const uint8_t *lengths_p, size_t lengths_p_bytes, const uint8_t *lengths_q,
                            size_t lengths_q_bytes, const uint8_t *sizes, size_t sizes_bytes,
                            const uint8_t *modes, size_t modes_bytes, const uint8_t *ladf_bounds,
                            size_t ladf_bounds_bytes, const uint8_t *ladf_offsets,
                            size_t ladf_offsets_bytes, uint64_t job, uint64_t component,
                            uint64_t vertical, uint64_t across_start, uint64_t along_start,
                            uint64_t across_end, uint64_t along_end, uint64_t ctb, uint64_t across_shift,
                            uint64_t along_shift, uint64_t qp_shift, uint64_t qp_stride,
                            uint64_t cb_shift, uint64_t cb_stride, uint64_t tu_stride, uint64_t qp_bias,
                            uint64_t tc_offset, uint64_t beta_offset, uint64_t palette, uint64_t ladf,
                            uint64_t minimum, uint64_t intervals, uint64_t big_endian);

bool ff_vive_vvd_component(uint64_t job, uint64_t component, uint64_t across_start, uint64_t along_start,
                           uint64_t across_end, uint64_t along_end);

bool ff_vive_vvd_ladf(uint64_t job, uint64_t x, uint64_t y, uint64_t *level);

bool ff_vive_vvd_filter(uint64_t job, uint64_t x, uint64_t y, uint64_t argument, uint8_t *edge,
                        size_t edge_bytes);
#endif
