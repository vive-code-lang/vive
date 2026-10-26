/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_OPUS_PACKET_H
#define VIVE_OPUS_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_opus_head(const uint8_t *, size_t, uint64_t offset, uint64_t size,
                    uint64_t *channels, uint64_t *pre_skip, uint64_t *input_rate, uint64_t *gain_q8);
bool vive_opus_packet(const uint8_t *, size_t, uint64_t offset, uint64_t size, uint64_t *samples_48k);
bool vive_opus_toc(const uint8_t *, size_t, uint64_t offset, uint64_t size, uint64_t *samples_48k);
#endif
