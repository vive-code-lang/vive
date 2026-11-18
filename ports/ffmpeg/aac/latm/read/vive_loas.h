/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LOAS_H
#define VIVE_LOAS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_loas_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_loas_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t *);
bool ff_vive_loas_progress(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
