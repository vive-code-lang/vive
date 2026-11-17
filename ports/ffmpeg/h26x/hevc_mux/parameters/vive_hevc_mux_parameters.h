/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_MUX_PARAMETERS_H
#define VIVE_HEVC_MUX_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define FF_VIVE_HMUX_PARAMETER(name) \
    bool name(const uint8_t *src, size_t size, uint64_t pos, uint64_t end, \
              uint64_t cap, uint64_t job, uint64_t *next, uint64_t *bad)
FF_VIVE_HMUX_PARAMETER(vive_mux_hevc_vps);
FF_VIVE_HMUX_PARAMETER(vive_mux_hevc_sps);
FF_VIVE_HMUX_PARAMETER(vive_mux_hevc_pps);

bool ff_vive_hmux_ptl_values(uint64_t job, uint64_t *tier, uint64_t *level, uint64_t *profile,
                            uint64_t *compat, uint64_t *constraints);
bool ff_vive_hmux_save_ptl(uint64_t job, uint64_t space, uint64_t tier, uint64_t profile,
                          uint64_t compat, uint64_t constraints, uint64_t level);
bool ff_vive_hmux_segmentation(uint64_t job, uint64_t *value);
bool ff_vive_hmux_save_segmentation(uint64_t job, uint64_t value);
bool ff_vive_hmux_temporal(uint64_t job, uint64_t *value);
bool ff_vive_hmux_save_layers(uint64_t job, uint64_t value);
bool ff_vive_hmux_save_id(uint64_t job, uint64_t value);
bool ff_vive_hmux_save_vps_layers(uint64_t job, uint64_t value);
bool ff_vive_hmux_save_alpha(uint64_t job, uint64_t value);
bool ff_vive_hmux_context(uint64_t job, uint64_t *layer, uint64_t *count);
bool ff_vive_hmux_vps_entry(uint64_t job, uint64_t index, uint64_t *id, uint64_t *layers);
bool ff_vive_hmux_save_nested(uint64_t job, uint64_t value);
bool ff_vive_hmux_save_chroma(uint64_t job, uint64_t format, uint64_t luma, uint64_t chroma);
bool ff_vive_hmux_save_parallelism(uint64_t job, uint64_t value);
#endif
