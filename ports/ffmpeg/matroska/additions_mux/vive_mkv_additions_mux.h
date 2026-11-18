/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_ADDITIONS_MUX_H
#define VIVE_MKV_ADDITIONS_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_mkw_hdr_payload(uint64_t job, uint64_t *status, uint64_t *size);
bool ff_vive_mkw_add_more(uint64_t job, uint64_t kind, uint64_t id,
                          uint64_t offset, uint64_t size);
bool vive_mkw_prefix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkw_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *);
bool vive_mkw_track(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t *);
bool vive_mkw_open_slot(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

#endif
