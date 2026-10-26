/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_G711_H
#define VIVE_G711_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool vive_g711_bulk(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

extern vive_g711_bulk vive_encode_alaw, vive_decode_alaw;
extern vive_g711_bulk vive_encode_mulaw, vive_decode_mulaw;

#endif
