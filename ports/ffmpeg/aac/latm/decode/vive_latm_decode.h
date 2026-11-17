/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LATM_DECODE_H
#define VIVE_LATM_DECODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_latmd_start(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,
                      uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_latmd_tail(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                     uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_latmd_copy_config(const uint8_t *,size_t,uint64_t,uint64_t,uint8_t *,size_t,uint64_t *);
bool vive_latmd_asc_window(uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_latmd_asc_update(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                           uint64_t *,uint64_t *,uint64_t *);
#endif
