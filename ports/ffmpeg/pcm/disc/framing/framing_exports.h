/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_DISC_FRAMING_EXPORTS_H
#define VIVE_DISC_FRAMING_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dvd_header(const uint8_t *packet, size_t size, uint64_t last,
                     uint64_t *state, uint64_t *key, uint64_t *bits, uint64_t *rate,
                     uint64_t *channels, uint64_t *bitrate, uint64_t *block, uint64_t *spb);
bool vive_dvd_config(uint8_t *header, size_t size, uint64_t bits, uint64_t channels,
                     uint64_t rate, uint64_t requested, uint64_t *allowed, uint64_t *align,
                     uint64_t *bitrate, uint64_t *block, uint64_t *spb, uint64_t *frame);
bool vive_dvd_send(uint64_t samples, uint64_t spb, uint64_t block, uint64_t *blocks, uint64_t *packet);
bool vive_dvd_receive(uint64_t bytes, uint64_t carry, uint64_t block, uint64_t spb, uint64_t *samples,
                      uint64_t *prefix, uint64_t *joined, uint64_t *direct, uint64_t *at, uint64_t *tail);
bool vive_dvd_preserve(const uint8_t *src, size_t size, uint8_t *pending, size_t capacity,
                       uint64_t offset, uint64_t *saved);
bool vive_bd_header(const uint8_t *packet, size_t size, uint64_t big, uint64_t *stage, uint64_t *bits,
                    uint64_t *rate, uint64_t *mask, uint64_t *bitrate, uint64_t *assignment,
                    uint64_t *samples, uint64_t *payload, uint64_t *consumed);
bool vive_bd_config(uint64_t bits, uint64_t rate, uint64_t mask, uint64_t *tag, uint64_t *frame);
bool vive_bd_send(uint8_t *header, size_t size, uint64_t tag, uint64_t samples,
                  uint64_t *packet, uint64_t *assignment);
#endif
