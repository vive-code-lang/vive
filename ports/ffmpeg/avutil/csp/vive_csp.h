/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_CSP_H
#define VIVE_AVUTIL_CSP_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include "vive_transfer.h"

bool vive_csp_luma_row(uint64_t, uint64_t *);
bool vive_csp_primary_row(uint64_t, uint64_t *);
bool vive_csp_gamma(uint64_t, uint64_t, uint64_t *);
bool vive_csp_match(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
