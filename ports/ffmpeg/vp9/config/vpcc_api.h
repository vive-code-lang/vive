/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VPCC_API_H
#define VIVE_VPCC_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_vpcc_record(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
bool vive_vpcc_features(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpcc_begin(uint64_t, uint64_t *);
bool ff_vive_vpcc_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpcc_report(uint64_t, uint64_t);
#endif
