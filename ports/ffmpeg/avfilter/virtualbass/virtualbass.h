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
    static inline bool vbs_##name(uint64_t arg, uint64_t *result)   \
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

bool vbs_format(uint64_t, uint64_t *);
bool vbs_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vbs_allocate(uint64_t, uint64_t, uint64_t *);
bool vbs_process(uint64_t, uint64_t, uint64_t);
bool vbs_free(uint64_t);
bool vbs_send(uint64_t, uint64_t, uint64_t *);

bool vive_virtualbass_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_virtualbass_samples(const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_virtualbass_formats(uint64_t, uint64_t *);
bool vive_virtualbass_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
