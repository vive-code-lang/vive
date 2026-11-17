/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_CSP_TRANSFER_H
#define VIVE_AVUTIL_CSP_TRANSFER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_csp_transfer_kind(uint64_t, uint64_t, uint64_t *);
bool vive_csp_curve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_csp_eotf(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t);
#endif
