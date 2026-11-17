/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_PARAMETERS_H
#define VIVE_AVCODEC_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_codecpar_alloc(uint64_t *);
bool vive_codecpar_free(uint64_t, uint64_t *);
bool vive_codecpar_transfer(uint64_t, uint64_t, uint64_t *);
bool vive_codecpar_bytes(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

/* Host projections used by the checked workers. */
bool ff_vive_cp_allocate(uint64_t *);
bool ff_vive_cp_category(uint64_t, uint64_t *);
bool ff_vive_cp_clear_extra(uint64_t);
bool ff_vive_cp_clear_sides(uint64_t);
bool ff_vive_cp_context_delay(uint64_t);
bool ff_vive_cp_copy_bytes(uint64_t, uint64_t, uint64_t);
bool ff_vive_cp_copy_layout(uint64_t, uint64_t *);
bool ff_vive_cp_defaults(uint64_t);
bool ff_vive_cp_dst(uint64_t, uint64_t *);
bool ff_vive_cp_extra_input(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cp_extra_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_cp_free(uint64_t);
bool ff_vive_cp_nomem(uint64_t *);
bool ff_vive_cp_padded_alloc(uint64_t, uint64_t *);
bool ff_vive_cp_project(uint64_t, uint64_t, uint64_t);
bool ff_vive_cp_release_extra(uint64_t);
bool ff_vive_cp_release_layout(uint64_t);
bool ff_vive_cp_release_sides(uint64_t);
bool ff_vive_cp_scalar_record(uint64_t, uint64_t);
bool ff_vive_cp_side_alloc(uint64_t, uint64_t *);
bool ff_vive_cp_side_array(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cp_side_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cp_side_input(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cp_side_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cp_src(uint64_t, uint64_t *);
bool ff_vive_cp_take(uint64_t, uint64_t *);
#endif
