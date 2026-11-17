/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWFEATURE_API_H
#define VIVE_VK_HWFEATURE_API_H
#include <stdbool.h>
#include <stdint.h>
bool vive_vkhwd_chain(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkhwd_needed(uint64_t, uint64_t, uint64_t);
bool ff_vkhwd_feature_head(uint64_t, uint64_t *);
bool ff_vkhwd_feature_row(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwd_attach(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwd_next(uint64_t, uint64_t *);
bool ff_vkhwd_copy_field(uint64_t, uint64_t, uint64_t);
#endif
