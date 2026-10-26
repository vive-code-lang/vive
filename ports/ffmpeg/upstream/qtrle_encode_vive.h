/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_QTRLE_ENCODE_H
#define VIVE_QTRLE_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_qtrle_encode_sizes(uint64_t width, uint64_t height, uint64_t depth,
                             uint64_t *work_size, uint64_t *packet_size);
bool vive_qtrle_encode(const uint8_t *src, size_t src_size, const uint8_t *prev, size_t prev_size,
                       uint8_t *work, size_t work_size, uint8_t *dst, size_t dst_size,
                       uint64_t width, uint64_t height, uint64_t pitch, uint64_t flipped,
                       uint64_t old_pitch, uint64_t old_flip, uint64_t depth, uint64_t ordinal,
                       uint64_t gop, uint64_t *packet_size, uint64_t *key);
bool vive_qtrle_history_new(uint64_t slot, uint64_t *installed);
bool vive_qtrle_history_update(uint64_t slot, uint64_t picture, uint64_t *status);
bool vive_qtrle_history_close(uint64_t slot, uint64_t *remaining);
#endif
