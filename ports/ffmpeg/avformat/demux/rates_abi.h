/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_RATES_ABI_H
#define VIVE_DEMUX_RATES_ABI_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool ff_vive_rate_timebase(uint64_t st, uint64_t *n, uint64_t *d);
bool ff_vive_rate_codec(uint64_t ctx, uint64_t st, uint64_t *fields, uint64_t *n, uint64_t *d, uint64_t *noheader, uint64_t *audio, uint64_t *tag, uint64_t *mpeg2, uint64_t *gif, uint64_t *hevc, uint64_t *h264);
bool ff_vive_rate_counters(uint64_t st, uint64_t *last, uint64_t *count, uint64_t *sum, uint64_t *gcd);
bool ff_vive_rate_put_counters(uint64_t st, uint64_t count, uint64_t sum, uint64_t gcd);
bool ff_vive_rate_put_last(uint64_t st, uint64_t ts);
bool ff_vive_rate_storage(uint64_t st, uint64_t *allocated);
bool ff_vive_rate_alloc(uint64_t st, uint64_t *err);
bool ff_vive_rate_accumulate(uint64_t st, uint64_t ts, uint64_t tn, uint64_t td, uint64_t count);
bool ff_vive_rate_best(uint64_t ctx, uint64_t st, uint64_t tn, uint64_t td, uint64_t count, uint64_t sum, uint64_t duration, uint64_t *numerator);
bool ff_vive_rate_count(uint64_t ctx, uint64_t *streams);
bool ff_vive_rate_stream(uint64_t ctx, uint64_t i, uint64_t *st, uint64_t *video);
bool ff_vive_rate_rate(uint64_t st, uint64_t *n, uint64_t *d, uint64_t *an, uint64_t *duration);
bool ff_vive_rate_set_rate(uint64_t st, uint64_t n, uint64_t d);
bool ff_vive_rate_use_average(uint64_t ctx, uint64_t st);
bool ff_vive_rate_log(uint64_t ctx, uint64_t rate, uint64_t error);
bool ff_vive_rate_release(uint64_t st);
bool vive_demux_rates_standard(uint64_t, uint64_t *);
bool vive_demux_rates_unreliable(uint64_t, uint64_t, uint64_t *);
bool vive_demux_rates_add(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_rates_calculate(uint64_t);
bool vive_demux_rates_accumulate(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_demux_rates_best(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
