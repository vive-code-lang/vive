/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_PPS_H
#define VIVE_HEVC_PPS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_pps_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_pps_close(uint64_t);
#endif
