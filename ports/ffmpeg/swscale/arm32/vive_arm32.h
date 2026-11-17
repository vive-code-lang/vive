/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_ARM32_H
#define VIVE_SWS_ARM32_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vive_arm_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_arm_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_arm_yuv_rgb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
