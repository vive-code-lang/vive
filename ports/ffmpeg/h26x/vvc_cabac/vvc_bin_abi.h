/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CABAC_BIN_ABI_H
#define VIVE_VVC_CABAC_BIN_ABI_H
#include <stdint.h>
#include <stdbool.h>

bool ff_vcb_stream(uint64_t lc, uint64_t *stream);
bool ff_vcb_decision(uint64_t lc, uint64_t index, uint64_t *value);
bool ff_vcb_bypass(uint64_t stream, uint64_t *value);
bool ff_vcb_terminate(uint64_t stream, uint64_t *value);
#endif
