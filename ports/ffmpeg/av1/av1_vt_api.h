/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_VT_API_H
#define VIVE_AV1_VT_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_av1_vt_record(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_av1_vt_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1vt_reset(uint64_t);
bool ff_vive_av1vt_append(uint64_t, uint64_t);
bool ff_vive_av1vt_decode(uint64_t, uint64_t *);
#endif
