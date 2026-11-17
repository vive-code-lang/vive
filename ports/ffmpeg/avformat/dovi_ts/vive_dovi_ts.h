/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_TRANSPORT_H
#define VIVE_DOVI_TRANSPORT_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_dovi_ts_descriptor(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
#endif
