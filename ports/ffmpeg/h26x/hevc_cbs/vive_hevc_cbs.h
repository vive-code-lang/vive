/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CBS_H
#define VIVE_HEVC_CBS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_hcbs_open(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hcbs_alloc(uint64_t, uint64_t *);
bool ff_vive_hcbs_syntax(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hcbs_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hcbs_retain(uint64_t, uint64_t *);
bool ff_vive_hcbs_active(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hcbs_clear(uint64_t, uint64_t);
bool ff_vive_hcbs_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_hcbs_remaining(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hcbs_size(uint64_t, uint64_t);
bool ff_vive_hcbs_retain_data(uint64_t);
bool ff_vive_hcbs_start(uint64_t, uint64_t, uint64_t);
bool ff_vive_hcbs_has_payload(uint64_t, uint64_t *);
bool ff_vive_hcbs_output(uint64_t, uint64_t *);
bool ff_vive_hcbs_unknown(uint64_t);
bool ff_vive_hcbs_slice_type(uint64_t, uint64_t *);
bool ff_vive_hcbs_missing(uint64_t);
bool ff_vive_hcbs_uninit(uint64_t);
bool ff_vive_hcbs_capacity(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hcbs_release(uint64_t, uint64_t, uint64_t);

bool vive_hevc_cbs_form(uint64_t, uint64_t *);
bool vive_hevc_cbs_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_cbs_discard(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_cbs_cleanup(uint64_t, uint64_t);
#endif
