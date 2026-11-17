/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PVF_H
#define VIVE_PVF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_pvf_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_pvf_header(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result);

bool ff_vive_pvf_skip(uint64_t, uint64_t);
bool ff_vive_pvf_line(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_pvf_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
