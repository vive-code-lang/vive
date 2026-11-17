/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MUX_PARAMETERS_H
#define VIVE_VVC_MUX_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define FF_VIVE_VMUX_PARAMETER(name) \
    bool name(const uint8_t *src, size_t size, uint64_t pos, uint64_t cap, \
              uint64_t job, uint64_t *next)
FF_VIVE_VMUX_PARAMETER(vive_mux_vvc_vps);
FF_VIVE_VMUX_PARAMETER(vive_mux_vvc_sps);
FF_VIVE_VMUX_PARAMETER(vive_mux_vvc_pps);
bool ff_vive_vmux_ps_header(uint64_t job, uint64_t *layers, uint64_t *old_profile, uint64_t *old_tier, uint64_t *old_level, uint64_t *frame, uint64_t *multi, uint64_t *profiles);
bool ff_vive_vmux_ps_put_header(uint64_t job, uint64_t profile, uint64_t tier, uint64_t level, uint64_t frame, uint64_t multi);
bool ff_vive_vmux_ps_constraints(uint64_t job, uint64_t bytes, uint64_t first, uint64_t last);
bool ff_vive_vmux_ps_next_level(uint64_t job, uint64_t index, uint64_t *value);
bool ff_vive_vmux_ps_level(uint64_t job, uint64_t index, uint64_t present, uint64_t value);
bool ff_vive_vmux_ps_profiles(uint64_t job, uint64_t count);
bool ff_vive_vmux_ps_subprofile(uint64_t job, uint64_t index, uint64_t id);
bool ff_vive_vmux_ps_layers(uint64_t job, uint64_t *count);
bool ff_vive_vmux_ps_put_layers(uint64_t job, uint64_t count);
bool ff_vive_vmux_ps_mark(uint64_t job);
bool ff_vive_vmux_ps_chroma(uint64_t job, uint64_t chroma);
bool ff_vive_vmux_ps_size(uint64_t job, uint64_t *width, uint64_t *height);
bool ff_vive_vmux_ps_put_size(uint64_t job, uint64_t width, uint64_t height);
bool ff_vive_vmux_ps_depth(uint64_t job, uint64_t precision);
#endif
