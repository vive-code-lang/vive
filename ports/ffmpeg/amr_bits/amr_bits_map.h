/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMR_BITS_MAP_H
#define VIVE_AMR_BITS_MAP_H
#include <stddef.h>
#include <stdint.h>

typedef struct ViveAMRBitMap {
    const uint8_t *data;
    size_t bytes;
} ViveAMRBitMap;

#define VIVE_AMR_ORDER_TABLE(entries) { (const uint8_t *)(entries), sizeof(entries) }
#endif
