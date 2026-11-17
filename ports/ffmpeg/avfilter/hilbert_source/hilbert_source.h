/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HILBERT_SOURCE_H
#define VIVE_HILBERT_SOURCE_H
#include "vive_fir_stream.h"
#include "windows_io.h"
#include "bessel_vive.h"
VIVE_FIR_API(hilbertsrc);
bool vive_hilbert_odd(uint64_t);
bool vive_hilbert_impulse(uint8_t *, size_t, uint64_t, uint64_t);
#endif
