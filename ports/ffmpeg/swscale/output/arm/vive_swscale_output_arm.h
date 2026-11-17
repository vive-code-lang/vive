/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_OUTPUT_ARM_H
#define VIVE_SWSCALE_OUTPUT_ARM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_arm_unsigned_tail(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
