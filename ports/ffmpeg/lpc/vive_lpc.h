/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_LPC_H
#define VIVE_AVCODEC_LPC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/* libavcodec uses the system cosine for its Hann window. */
static inline bool vive_lpc_cos(uint64_t bits, uint64_t *out)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    x = cos(x);
    memcpy(out, &x, sizeof(x));
    return true;
}

bool vive_ff_lpc_callback_window(const uint8_t *input, size_t input_size,
                                  uint8_t *output, size_t output_size,
                                  uint64_t count, uint64_t big, uint64_t mode);
bool vive_ff_lpc_callback_correlate(const uint8_t *padded, size_t input_size,
                                    uint8_t *output, size_t output_size,
                                    uint64_t origin, uint64_t count, uint64_t lag,
                                    uint64_t big, uint64_t mode);

bool vive_ff_lpc_fit(const uint8_t *samples, size_t input_bytes,
                     uint8_t *coefs, size_t coef_bytes,
                     uint8_t *shifts, size_t shift_bytes,
                     uint8_t *work, size_t work_bytes,
                     uint8_t *window, size_t window_bytes,
                     uint64_t count, uint64_t min_order, uint64_t max_order,
                     uint64_t precision, uint64_t kind, uint64_t passes,
                     uint64_t method, uint64_t min_shift, uint64_t max_shift,
                     uint64_t zero_shift, uint64_t big_endian, uint64_t arithmetic,
                     uint64_t *order);
bool vive_ff_lpc_ref_i32(const uint8_t *samples, size_t input_bytes,
                         uint8_t *refs, size_t ref_bytes,
                         uint8_t *window, size_t window_bytes,
                         uint8_t *work, size_t work_bytes,
                         uint64_t count, uint64_t order, uint64_t big, uint64_t mode);
bool vive_ff_lpc_ref_f32(const uint8_t *samples, size_t input_bytes,
                         uint8_t *refs, size_t ref_bytes,
                         uint8_t *window, size_t window_bytes,
                         uint8_t *work, size_t work_bytes,
                         uint64_t count, uint64_t order, uint64_t origin, uint64_t big, uint64_t mode,
                         uint64_t *ratio);
#endif
