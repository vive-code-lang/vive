/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacqf_stats(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacqf_band(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aacqf_scale(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacqf_book(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacqf_get_scale(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacqf_log(uint64_t, uint64_t *);
bool ff_vive_aacqf_round(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacqf_prepare(uint64_t);
bool ff_vive_aacqf_peak(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacqf_lookup(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacqf_assess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacqf_delta(uint64_t, uint64_t, uint64_t *);
bool vive_aacqf_bound(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacqf_special(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t);
bool vive_aacqf_fast(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
