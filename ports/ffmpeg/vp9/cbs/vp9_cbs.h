/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_CBS_H
#define VIVE_VP9_CBS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_cbs_split(const uint8_t *, size_t, uint64_t, uint64_t *result);
bool vive_vp9_cbs_assemble(uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_cbs_payload(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp9_cbs_reset_refs(uint8_t *, size_t);
bool vive_vp9_cbs_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
bool vive_vp9_cbs_frame(uint64_t);
bool vive_vp9_cbs_index(uint64_t);
bool ff_vive_vp9_cbs_append(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_cbs_read_index(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_cbs_frame_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_cbs_notice(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_cbs_share(uint64_t);
bool ff_vive_vp9_cbs_reserve(uint64_t, uint64_t);
bool ff_vive_vp9_cbs_copy_unit(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_cbs_finish_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_cbs_bits(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_cbs_event(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_cbs_member(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
