/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_CONTROL_H
#define VIVE_AVC_CABAC_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_mode(const uint8_t *data, size_t size, uint8_t *states, size_t state_bytes,
                         uint64_t low, uint64_t range, uint64_t end, uint64_t unchecked,
                         uint64_t kind, uint64_t si, uint64_t left, uint64_t top, uint64_t offset,
                         uint64_t *next_low, uint64_t *next_range, uint64_t *used, uint64_t *type,
                         uint64_t *partitions, uint64_t *pattern, uint64_t *prediction);
bool vive_avc_cabac_flag(const uint8_t *data, size_t size, uint8_t *states, size_t state_bytes,
                         uint64_t low, uint64_t range, uint64_t end, uint64_t unchecked,
                         uint64_t index, uint64_t *next_low, uint64_t *next_range,
                         uint64_t *used, uint64_t *value);
bool vive_avc_cabac_qp(const uint8_t *data, size_t size, uint8_t *states, size_t state_bytes,
                       uint64_t low, uint64_t range, uint64_t end, uint64_t unchecked,
                       uint64_t qp, uint64_t last, uint64_t depth, uint64_t *next_low, uint64_t *next_range,
                       uint64_t *used, uint64_t *delta, uint64_t *quantizer, uint64_t *status);
bool vive_avc_cabac_neighbor_counts(uint8_t *cache, size_t bytes, uint64_t build, uint64_t mode,
                                   uint64_t left0, uint64_t left1, uint64_t top);
bool vive_avc_cabac_macroblock(uint64_t job, uint64_t invalid, uint64_t *status);
#endif

bool ff_vive_avc_mb_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *stride, uint64_t *kind,
                             uint64_t *aff,
                             uint64_t *previous_skip,
                             uint64_t *next_skip,
                             uint64_t *chroma,
                             uint64_t *depth,
                             uint64_t *allowed);
bool ff_vive_avc_mb_address(uint64_t job, uint64_t xy);
bool ff_vive_avc_mb_skip(uint64_t job, uint64_t x, uint64_t y, uint64_t *skip);
bool ff_vive_avc_mb_provisional(uint64_t job, uint64_t xy);
bool ff_vive_avc_mb_next_skip(uint64_t job, uint64_t skip);
bool ff_vive_avc_mb_field(uint64_t job);
bool ff_vive_avc_mb_finish_skip(uint64_t job);
bool ff_vive_avc_mb_neighbors(uint64_t job);
bool ff_vive_avc_mb_mode(uint64_t job, uint64_t *flags, uint64_t *partitions, uint64_t *pattern,
                         uint64_t *pred,
                         uint64_t *field);
bool ff_vive_avc_mb_register(uint64_t job, uint64_t is_intra, uint64_t pred);
bool ff_vive_avc_mb_pcm_position(uint64_t job, uint64_t *low, uint64_t *left, uint64_t *precision);
bool ff_vive_avc_mb_pcm_restart(uint64_t job, uint64_t back, uint64_t size, uint64_t *status);
bool ff_vive_avc_mb_pcm_record(uint64_t job, uint64_t mode, uint64_t pattern, uint64_t nnz);
bool ff_vive_avc_mb_prediction(uint64_t job, uint64_t mode, uint64_t parts, uint64_t allowed,
                               uint64_t *updated,
                               uint64_t *transform,
                               uint64_t *status);
bool ff_vive_avc_mb_luma_pattern(uint64_t job, uint64_t *value);
bool ff_vive_avc_mb_chroma_pattern(uint64_t job, uint64_t *value);
bool ff_vive_avc_mb_gray_chroma(uint64_t job);
bool ff_vive_avc_mb_store_pattern(uint64_t job, uint64_t cbp);
bool ff_vive_avc_mb_transform(uint64_t job, uint64_t *bit);
bool ff_vive_avc_mb_neighbor_counts(uint64_t job, uint64_t mode);
bool ff_vive_avc_mb_store_type(uint64_t job, uint64_t mode);
bool ff_vive_avc_mb_quantizer(uint64_t job, uint64_t *status, uint64_t *qp);
bool ff_vive_avc_mb_scan(uint64_t job, uint64_t field, uint64_t zero);
bool ff_vive_avc_mb_luma(uint64_t job, uint64_t plane, uint64_t mode, uint64_t cbp);
bool ff_vive_avc_mb_dc(uint64_t job, uint64_t plane, uint64_t block, uint64_t count);
bool ff_vive_avc_mb_ac(uint64_t job, uint64_t plane, uint64_t index, uint64_t block, uint64_t table);
bool ff_vive_avc_mb_clear(uint64_t job, uint64_t plane);
bool ff_vive_avc_mb_no_delta(uint64_t job);
bool ff_vive_avc_mb_finish(uint64_t job);
#endif
