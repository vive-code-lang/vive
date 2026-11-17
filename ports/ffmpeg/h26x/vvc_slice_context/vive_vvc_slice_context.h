/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SLICE_CONTEXT_H
#define VIVE_VVC_SLICE_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ventries_release(uint64_t);
bool ff_vive_ventries_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ventries_cabac(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ventries_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_cabac_entries(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_symmetric_refs(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vslice_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vslice_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vslice_capacity(uint64_t, uint64_t);
bool ff_vive_vslice_exists(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vslice_drop_refs(uint64_t, uint64_t);
bool ff_vive_vslice_drop_entries(uint64_t, uint64_t);
bool ff_vive_vslice_drop(uint64_t, uint64_t);
bool ff_vive_vslice_drop_storage(uint64_t);
bool ff_vive_vslice_clear(uint64_t);
bool vive_vvc_reserve_slices(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_free_slices(uint64_t, uint64_t, uint64_t);
#endif
