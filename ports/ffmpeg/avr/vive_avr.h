/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVR_H
#define VIVE_AVR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_avr_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_avr_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);

bool ff_vive_avr_stream(uint64_t, uint64_t *);
bool ff_vive_avr_skip(uint64_t, uint64_t);
bool ff_vive_avr_get(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avr_request(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avr_field(uint64_t, uint64_t, uint64_t);
bool ff_vive_avr_codec(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_avr_finish(uint64_t, uint64_t, uint64_t);
#endif
