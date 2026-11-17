/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_SUPERFRAME_H
#define VIVE_VP9_SUPERFRAME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp9_sf_merge(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t *);
bool vive_vp9_sf_flush(uint64_t, uint64_t);
bool vive_vp9_sf_write(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_sf_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp9_sf_split(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t *, uint64_t *);

bool ff_vive_sf_keep(uint64_t, uint64_t);
bool ff_vive_sf_allocate(uint64_t, uint64_t);
bool ff_vive_sf_copy_payload(uint64_t, uint64_t, uint64_t);
bool ff_vive_sf_write_index(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sf_copy_properties(uint64_t, uint64_t);
bool ff_vive_sf_release_slot(uint64_t, uint64_t);
bool ff_vive_sf_empty_cache(uint64_t);
bool ff_vive_sf_reject_input(uint64_t, uint64_t);
bool ff_vive_sf_forward(uint64_t);
bool ff_vive_sf_reference_frame(uint64_t, uint64_t, uint64_t);
bool ff_vive_sf_suppress_pts(uint64_t);
bool ff_vive_sf_release_source(uint64_t);
bool ff_vive_sf_reject_size(uint64_t, uint64_t);
#endif
