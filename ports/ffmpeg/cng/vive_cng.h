/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_CNG_H
#define VIVE_AVCODEC_CNG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cng_decoder_seed(uint8_t *, size_t, uint8_t *, size_t);
bool vive_cng_decoder_flush(uint8_t *, size_t);
bool vive_cng_receive(const uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cng_decode_signal(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_cng_decode_output(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
