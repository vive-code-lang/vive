/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DMVR_H
#define VIVE_VVC_DMVR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_dmvr_search(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_dmvr_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_dmvr_parabola(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdm_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t);
bool ff_vive_vdm_sad(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdm_vector(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vdm_field(uint64_t, uint64_t);
#endif
