/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_DESIGN_SOURCE_H
#define VIVE_FIR_DESIGN_SOURCE_H
#include "vive_fir_stream.h"
#include "windows_io.h"
#include "bessel_vive.h"

VIVE_FIR_API(afirsrc);
bool vive_fir_design_init(uint64_t, uint64_t, uint64_t *);
bool vive_fir_design_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fir_design_points(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *);
bool vive_fir_design_spectrum(const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t);
bool vive_fir_design_taps(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t);
bool vive_afirsrc_window(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

bool vfd_warn_even(uint64_t, uint64_t);
bool vfd_begin_list(uint64_t, uint64_t, uint64_t *);
bool vfd_read_number(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vfd_store_number(uint64_t, uint64_t, uint64_t, uint64_t);
bool vfd_reserve_list(uint64_t, uint64_t, uint64_t);
bool vfd_point_check(uint64_t, uint64_t *);
bool vfd_log_issue(uint64_t, uint64_t);
bool vfd_reserve_spectrum(uint64_t, uint64_t);
bool vfd_open_inverse(uint64_t, uint64_t, uint64_t *);
bool vfd_reserve_taps(uint64_t, uint64_t);
bool vfd_reserve_window(uint64_t, uint64_t);
bool vfd_fill_window(uint64_t);
bool vfd_fill_spectrum(uint64_t, uint64_t);
bool vfd_inverse(uint64_t, uint64_t);
bool vfd_fill_taps(uint64_t, uint64_t);
bool vfd_start_clock(uint64_t);
bool vfd_trig(uint64_t, uint64_t *, uint64_t *);
#endif
