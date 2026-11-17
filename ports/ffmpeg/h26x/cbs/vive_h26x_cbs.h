/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CBS_H
#define VIVE_H26X_CBS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_cbs_allocate(uint64_t, uint64_t);
bool ff_vive_cbs_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_copy_aligned(uint64_t, uint64_t, uint64_t);
bool ff_vive_cbs_create_ref(uint64_t, uint64_t);
bool ff_vive_cbs_discard(uint64_t);
bool ff_vive_cbs_missing_stop(uint64_t);
bool ff_vive_cbs_nal_trim(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_peek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_publish(uint64_t, uint64_t);
bool ff_vive_cbs_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_cbs_release(uint64_t);
bool ff_vive_cbs_resize(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_set_padding(uint64_t, uint64_t);
bool ff_vive_cbs_suffix(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_unit_info(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cbs_unit_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_warn_padding(uint64_t);
bool ff_vive_cbs_write_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_zero_padding(uint64_t, uint64_t, uint64_t);

bool vive_cbs_read_golomb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_cbs_write_golomb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_cbs_tail(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cbs_zero_byte(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cbs_trim(const uint8_t *, size_t, uint64_t *);
bool vive_cbs_escape_unit(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cbs_slice_data(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cbs_add_units(uint64_t, uint64_t, uint64_t *);
bool vive_cbs_assemble(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
