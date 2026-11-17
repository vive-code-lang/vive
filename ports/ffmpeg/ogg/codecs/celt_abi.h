/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_CELT_H
#define VIVE_OGG_CELT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_celt_allocate(uint64_t *address);
bool ff_vive_celt_release(uint64_t address);
bool ff_vive_celt_extra(uint64_t context, uint64_t *status);
bool ff_vive_celt_fields(uint64_t context, uint64_t rate, uint64_t channels, uint64_t config);
bool ff_vive_celt_clock(uint64_t context, uint64_t rate);
bool ff_vive_celt_attach(uint64_t context, uint64_t address);
bool ff_vive_celt_advance(uint64_t address, uint64_t count);
bool ff_vive_celt_comments(uint64_t context, const uint8_t *packet, size_t size);

bool vive_ogg_celt_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t
                        *);
bool vive_ogg_celt_header(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                          uint64_t *, uint64_t *);
#endif
