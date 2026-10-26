/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AES3_EXPORTS_H
#define VIVE_AES3_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aes3_format(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aes3_header(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aes3_packet_size(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aes3_pack(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t *, uint64_t *);
bool vive_aes3_unpack(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
