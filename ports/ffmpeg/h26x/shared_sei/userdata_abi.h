/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_SEI_USERDATA_ABI_H
#define VIVE_H26X_SEI_USERDATA_ABI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ud_advance(uint64_t, uint64_t);
bool ff_vive_ud_errors(uint64_t *, uint64_t *);
bool ff_vive_ud_hevc_support(uint64_t *);
bool ff_vive_ud_unsupported(uint64_t, uint64_t, uint64_t);
bool ff_vive_ud_unknown_atsc(uint64_t, uint64_t);
bool ff_vive_ud_set_afd(uint64_t, uint64_t);
bool ff_vive_ud_aux_payload(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ud_unref(uint64_t, uint64_t);
bool ff_vive_ud_alloc(uint64_t, uint64_t *);
bool ff_vive_ud_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_ud_set_lcevc(uint64_t, uint64_t);
bool ff_vive_ud_hdr_alloc(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ud_hdr_parse(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ud_hdr_install(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ud_free(uint64_t);
bool ff_vive_ud_reserve(uint64_t, uint64_t *);
bool ff_vive_ud_append(uint64_t, uint64_t, uint64_t);
bool ff_vive_ud_build(uint64_t, uint64_t);

#endif
