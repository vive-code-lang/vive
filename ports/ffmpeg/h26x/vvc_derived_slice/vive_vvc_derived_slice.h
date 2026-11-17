/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DERIVED_SLICE_H
#define VIVE_VVC_DERIVED_SLICE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_sh_entries(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_vvc_sh_derive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool ff_vive_vsh_addresses(uint64_t, uint64_t, uint64_t);
bool ff_vive_vsh_alf_available(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsh_alf_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsh_chroma_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsh_coding(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsh_entries(uint64_t);
bool ff_vive_vsh_entry_flag(uint64_t, uint64_t *);
bool ff_vive_vsh_luma_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsh_map_parameters(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsh_offsets(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsh_partitions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsh_publish_offsets(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vsh_publish_partition(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vsh_publish_subdivisions(uint64_t, uint64_t, uint64_t);
bool ff_vive_vsh_qp(uint64_t, uint64_t);
bool ff_vive_vsh_rect(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsh_retain(uint64_t);
bool ff_vive_vsh_subdivisions(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsh_subpicture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsh_tile(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsh_weights(uint64_t);
#endif
