/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_DESIGN_API_H
#define VIVE_FIREQ_DESIGN_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fireq_generate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fireq_publish(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_fireq_response(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t host, uint64_t rate,
                         uint64_t size, uint64_t n, uint64_t fir, uint64_t window, uint64_t scale,
                         uint64_t minimum, uint64_t big, uint64_t *invalid);
bool vive_fireq_minimum(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t host, uint64_t n, uint64_t fir,
                        uint64_t size, uint64_t dump, uint64_t big);
bool vive_fireq_dump(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                     uint64_t host, uint64_t channel, uint64_t rate, uint64_t size,
                     uint64_t n, uint64_t fir, uint64_t scale, uint64_t minimum,
                     uint64_t zero, uint64_t big);
bool fqd_reset_entries(uint64_t);
bool fqd_eval_entries(uint64_t, uint64_t *, uint64_t *);
bool fqd_parse_gain(uint64_t, uint64_t *);
bool fqd_open_dump(uint64_t, uint64_t *);
bool fqd_report(uint64_t, uint64_t);
bool fqd_response(uint64_t, uint64_t, uint64_t *);
bool fqd_dump(uint64_t, uint64_t);
bool fqd_publish(uint64_t, uint64_t);
bool fqd_eval_gain(uint64_t, uint64_t, uint64_t *);
bool fqd_transform(uint64_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool fqd_min_phase(uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool fqd_heading(uint64_t, uint64_t, uint64_t);
bool fqd_time_row(uint64_t, uint64_t, uint64_t);
bool fqd_frequency_row(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
