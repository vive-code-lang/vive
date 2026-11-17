/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacms_band(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aacms_replace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacms_book(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacms_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacms_thresholds(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacms_cost(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacms_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aacms_pair(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aacms_peak(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aacms_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_aacms_apply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
