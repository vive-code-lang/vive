/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_ADDITIONAL_H
#define VIVE_MKV_ADDITIONAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_mka_high_id(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mka_missing(uint64_t, uint64_t);
bool ff_vive_mka_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mka_hdr_alloc(uint64_t);
bool ff_vive_mka_hdr_parse(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mka_hdr_publish(uint64_t, uint64_t *);
bool ff_vive_mka_hdr_free(uint64_t);
bool ff_vive_mka_publish_bytes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mka_pack(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mka_handle(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
