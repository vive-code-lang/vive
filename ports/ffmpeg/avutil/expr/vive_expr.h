/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_EXPR_H
#define VIVE_AVUTIL_EXPR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_expr_compact(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_expr_number(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_expr_parse(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_expr_evaluate(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_expr_count(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vex_number(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vex_db_gain(uint64_t, uint64_t *);
bool ff_vex_candidate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vex_callback(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_diagnostic(uint64_t, uint64_t, uint64_t);
bool ff_vex_math1(uint64_t, uint64_t, uint64_t *);
bool ff_vex_math2(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vex_long(uint64_t, uint64_t *);
bool ff_vex_seed_word(uint64_t, uint64_t *);
bool ff_vex_clock(uint64_t *);
bool ff_vex_constant(uint64_t, uint64_t, uint64_t *);
bool ff_vex_invoke(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vex_print(uint64_t, uint64_t, uint64_t);
#endif
