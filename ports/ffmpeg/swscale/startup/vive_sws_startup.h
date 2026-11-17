/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_STARTUP_H
#define VIVE_SWS_STARTUP_H
#include <stdbool.h>
#include <stdint.h>
bool vive_sws_start_horizontal(uint64_t, uint64_t, uint64_t *);
bool vive_sws_start_range(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_start_portable(uint64_t, uint64_t, uint64_t);
bool vive_sws_start_platform(uint64_t, uint64_t);
bool ff_vive_sws_start_describe(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_start_xyz(uint64_t);
bool ff_vive_sws_start_output(uint64_t);
bool ff_vive_sws_start_input(uint64_t);
bool ff_vive_sws_start_set_horizontal(uint64_t, uint64_t);
bool ff_vive_sws_start_fast_horizontal(uint64_t);
bool ff_vive_sws_start_set_chroma(uint64_t);
bool ff_vive_sws_start_range_init(uint64_t);
bool ff_vive_sws_start_set_range(uint64_t, uint64_t);
bool ff_vive_sws_start_coefficients(uint64_t);
bool ff_vive_sws_start_cpu_range(uint64_t);
bool ff_vive_sws_start_base(uint64_t);
bool ff_vive_sws_start_cpu_scale(uint64_t);
#endif
