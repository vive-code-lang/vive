/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TX_PLAN_H
#define VIVE_FFMPEG_TX_PLAN_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool vive_tx_plan_request(uint64_t family, uint64_t length, uint64_t flags, uint64_t present,
                          uint64_t *normalized, uint64_t *scale);
bool vive_tx_plan_required(uint64_t flags, uint64_t *required);
bool vive_tx_plan_candidate(const uint8_t *factors, size_t size, uint64_t big, uint64_t mode,
                            uint64_t family, uint64_t candidate_family, uint64_t backward,
                            uint64_t required_flags, uint64_t flags, uint64_t cpu, uint64_t hardware,
                            uint64_t base, uint64_t length, uint64_t minimum, uint64_t maximum,
                            uint64_t required_factors, uint64_t *accepted, uint64_t *priority,
                            uint64_t *product, uint64_t *leftover);
#endif
