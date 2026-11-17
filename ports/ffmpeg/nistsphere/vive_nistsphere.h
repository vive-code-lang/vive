/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_NISTSPHERE_H
#define VIVE_NISTSPHERE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_nist_probe(const uint8_t *, size_t, uint64_t *);
bool vive_nist_header(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_nist_stream(uint64_t, uint64_t *);
bool ff_vive_nist_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_nist_eof(uint64_t, uint64_t *);
bool ff_vive_nist_position(uint64_t, uint64_t *);
bool ff_vive_nist_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_nist_marker(uint64_t, uint64_t *);
bool ff_vive_nist_diagnose(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_nist_skip(uint64_t, uint64_t);
bool ff_vive_nist_metadata(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_nist_field(uint64_t, uint64_t, uint64_t);
#endif
