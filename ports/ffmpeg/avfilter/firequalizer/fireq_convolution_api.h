/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_CONVOLUTION_API_H
#define VIVE_FIREQ_CONVOLUTION_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fireq_convolute(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vfeq_convolution_tx(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
