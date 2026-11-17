/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_NUMBER_H
#define VIVE_OPT_NUMBER_H
#include <stdbool.h>
#include <stdint.h>
bool vive_ff_number_as_ratio(uint64_t, uint64_t *, uint64_t *);
bool vive_ff_number_signed32(uint64_t, uint64_t *);
bool vive_ff_number_read(uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_number_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_number_set(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_number_get(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_number_load32(uint64_t, uint64_t *);
bool ff_vive_number_load64(uint64_t, uint64_t *);
bool ff_vive_number_load_q(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_number_store32(uint64_t, uint64_t);
bool ff_vive_number_store64(uint64_t, uint64_t);
bool ff_vive_number_store_q(uint64_t, uint64_t, uint64_t);
bool ff_vive_number_constant(uint64_t, uint64_t *);
bool ff_vive_number_reduce(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_number_report_range(uint64_t, uint64_t, uint64_t);
bool ff_vive_number_report_flag(uint64_t, uint64_t, uint64_t);
bool ff_vive_number_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_number_lookup(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_number_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
