/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_SOURCES_H
#define VIVE_FIR_SOURCES_H
#include "vive_fir_stream.h"
#include "windows_io.h"
VIVE_FIR_API(fir_coeff);
bool vfdelay_first(uint64_t, uint64_t);
bool vfdelay_copy(uint64_t, uint64_t);
bool vive_delay_taps(uint64_t, uint64_t, uint64_t *);
bool vive_delay_impulse(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_delay_frame(uint64_t, uint64_t, uint64_t);
#endif
