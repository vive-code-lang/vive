/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_EQ_SOURCE_H
#define VIVE_FIR_EQ_SOURCE_H
#include "vive_fir_stream.h"
VIVE_FIR_API(afireqsrc);

bool vive_fir_eq_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fir_eq_bands(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t *);
bool vive_fir_eq_response(const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vfe_begin_list(uint64_t, uint64_t, uint64_t *);
bool vfe_read_number(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vfe_store_number(uint64_t, uint64_t, uint64_t, uint64_t);
bool vfe_reserve_list(uint64_t, uint64_t, uint64_t);
bool vfe_preset_bands(uint64_t);
bool vfe_free_bands(uint64_t);
bool vfe_preset_gains(uint64_t);
bool vfe_counts(uint64_t, uint64_t *, uint64_t *);
bool vfe_invalid_points(uint64_t);
bool vfe_prepare_bands(uint64_t, uint64_t, uint64_t *);
bool vfe_reserve_work(uint64_t, uint64_t);
bool vfe_inverse_plan(uint64_t, uint64_t, uint64_t *);
bool vfe_reserve_taps(uint64_t, uint64_t);
bool vfe_response(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vfe_start_clock(uint64_t);
bool vfe_exp10(uint64_t, uint64_t *);
bool vfe_forward_plan(uint64_t, uint64_t, uint64_t *);
bool vfe_log(uint64_t, uint64_t *);
bool vfe_transform(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vfe_exp(uint64_t, uint64_t *);
bool vfe_trig(uint64_t, uint64_t *, uint64_t *);
#endif
