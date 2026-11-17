/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_TIME_API_H
#define VIVE_AVUTIL_TIME_API_H
#include <stdbool.h>
#include <stdint.h>

/* Signed timestamps use their 64-bit representation. AVRational members and
   AVRounding use the low 32 bits. Delta interprets duration as a signed low-32-bit
   C int and writes two distinct outputs on success. */
bool vive_av_rescale_rnd(uint64_t a, uint64_t b, uint64_t c, uint64_t rnd, uint64_t *out);
bool vive_av_rescale_q_rnd(uint64_t a, uint64_t sn, uint64_t sd, uint64_t dn, uint64_t dd, uint64_t rnd, uint64_t *out);
bool vive_av_compare_ts(uint64_t a, uint64_t an, uint64_t ad, uint64_t b, uint64_t bn, uint64_t bd, uint64_t *out);
bool vive_av_add_stable(uint64_t tn, uint64_t td, uint64_t ts, uint64_t inum, uint64_t iden, uint64_t inc, uint64_t *out);
bool vive_av_rescale_delta(uint64_t inum, uint64_t iden, uint64_t ts, uint64_t fn, uint64_t fd, uint64_t duration, uint64_t last, uint64_t onum, uint64_t oden, uint64_t *out, uint64_t *next_last);
bool vive_av_gcd(uint64_t a, uint64_t b, uint64_t *out);
bool vive_av_compare_mod(uint64_t a, uint64_t b, uint64_t mod, uint64_t *out);
bool vive_av_timestamp_add(uint64_t tn, uint64_t td, uint64_t ts, uint64_t inum, uint64_t iden, uint64_t inc, uint64_t *out);
bool vive_av_rescale_timestamp_delta(uint64_t inum, uint64_t iden, uint64_t ts, uint64_t fn, uint64_t fd, uint64_t duration, uint64_t last, uint64_t onum, uint64_t oden, uint64_t *out, uint64_t *next_last);
#endif
