/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIRTUALBASS_H
#define VIVE_FFMPEG_VIRTUALBASS_H

#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Transport binary64 values to the same libm used by the FFmpeg executable. */
#define VBS_MATH(name)                                              \
    static inline bool ff_vive_virtualbass_##name(uint64_t arg, uint64_t *result)   \
    {                                                              \
        double x;                                                  \
        memcpy(&x, &arg, sizeof(x));                               \
        x = name(x);                                               \
        memcpy(result, &x, sizeof(x));                             \
        return true;                                               \
    }
VBS_MATH(tan)
VBS_MATH(atan)
VBS_MATH(sin)
#undef VBS_MATH

bool ff_vive_virtualbass_format(uint64_t, uint64_t *);
bool ff_vive_virtualbass_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_virtualbass_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_virtualbass_process(uint64_t, uint64_t, uint64_t);
bool ff_vive_virtualbass_free(uint64_t);
bool ff_vive_virtualbass_send(uint64_t, uint64_t, uint64_t *);

bool vive_virtualbass_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_virtualbass_samples(const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_virtualbass_formats(uint64_t, uint64_t *);
bool vive_virtualbass_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
