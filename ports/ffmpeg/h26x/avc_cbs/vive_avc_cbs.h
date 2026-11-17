/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CBS_H
#define VIVE_AVC_CBS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_avc_cbs_syntax(uint64_t, uint64_t *);
bool vive_avc_cbs_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_cbs_discard(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_cbs_finish(uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_avcu_open(uint64_t);
bool ff_vive_avcu_allocate(uint64_t);
bool ff_vive_avcu_syntax(uint64_t, uint64_t);
bool ff_vive_avcu_missing_writer(uint64_t);
bool ff_vive_avcu_select_parameter(uint64_t, uint64_t);
bool ff_vive_avcu_refcount(uint64_t);
bool ff_vive_avcu_matches(uint64_t, uint64_t *);
bool ff_vive_avcu_clear_active(uint64_t);
bool ff_vive_avcu_store_parameter(uint64_t);
bool ff_vive_avcu_slice_cursor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcu_slice_size(uint64_t, uint64_t);
bool ff_vive_avcu_retain_slice(uint64_t);
bool ff_vive_avcu_publish_slice(uint64_t, uint64_t, uint64_t);
bool ff_vive_avcu_has_slice(uint64_t, uint64_t *);
bool ff_vive_avcu_write_slice(uint64_t);
bool ff_vive_avcu_header(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcu_missing_header(uint64_t);
bool ff_vive_avcu_release_packet(uint64_t);
bool ff_vive_avcu_release_parameter(uint64_t, uint64_t, uint64_t);
bool ff_vive_avcu_reset_active(uint64_t);
#endif
