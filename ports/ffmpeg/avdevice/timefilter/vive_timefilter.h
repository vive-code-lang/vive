/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TIMEFILTER_H
#define VIVE_TIMEFILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_timefilter_init(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_timefilter_reset(uint8_t *, size_t);
bool vive_timefilter_update(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_timefilter_eval(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
