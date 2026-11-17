/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CONFIGURATION_H
#define VIVE_H26X_CONFIGURATION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cbs_cfg_record(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_cbs_cfg_split(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cfg_mark(uint64_t);
bool ff_vive_cfg_width(uint64_t, uint64_t);
bool ff_vive_cfg_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cfg_add(uint64_t, uint64_t *);
bool ff_vive_cfg_version(uint64_t, uint64_t);
bool ff_vive_cfg_array(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cfg_remaining(uint64_t, uint64_t);
#endif
