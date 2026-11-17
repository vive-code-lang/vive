/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_CAPABILITIES_H
#define VIVE_CODEC_CAPABILITIES_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ccfg_defaults(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ccfg_query(uint64_t x0, uint64_t x1, uint64_t *result);
bool ff_vive_ccfg_bound(uint64_t, uint64_t *);
bool ff_vive_ccfg_count(uint64_t, uint64_t);
bool ff_vive_ccfg_custom(uint64_t, uint64_t *);
bool ff_vive_ccfg_field(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ccfg_invalid(uint64_t *);
bool ff_vive_ccfg_list(uint64_t, uint64_t);
bool ff_vive_ccfg_mask(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ccfg_media(uint64_t, uint64_t *);
bool ff_vive_ccfg_query(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ccfg_selected(uint64_t, uint64_t *);
bool ff_vive_ccfg_slice(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ccfg_table(uint64_t, uint64_t, uint64_t *);
#endif
