/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_EXPRESSION_H
#define VIVE_OPT_EXPRESSION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ff_opt_expr_term(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_opt_expr_part(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ff_opt_expr_set(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_decimal(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_expr_term(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_next(uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_expr_numbers(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_expr_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_binding(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_expr_predefined(uint64_t, uint64_t *);
bool ff_vive_expr_evaluate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_expr_old_flags(uint64_t, uint64_t *);
bool ff_vive_expr_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_expr_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_expr_read_part(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *);
bool ff_vive_expr_advance(uint64_t, uint64_t, uint64_t *);
#endif
