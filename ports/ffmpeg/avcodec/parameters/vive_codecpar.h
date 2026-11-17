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
#endif
