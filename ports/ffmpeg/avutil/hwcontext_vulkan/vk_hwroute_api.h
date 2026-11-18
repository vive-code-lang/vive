/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWROUTE_API_H
#define VIVE_VK_HWROUTE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vkhwr_map(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwr_cuda(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwr_software(uint64_t, uint64_t, uint64_t *);
bool vive_vkhwr_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkhwr_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
