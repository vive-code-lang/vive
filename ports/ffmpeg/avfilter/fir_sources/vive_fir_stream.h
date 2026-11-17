/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_STREAM_H
#define VIVE_FIR_STREAM_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#define VIVE_FIR_API(tag) \
    bool ff_vive_fir_##tag##_eof(uint64_t, uint64_t); \
    bool ff_vive_fir_##tag##_get(uint64_t, uint64_t, uint64_t *); \
    bool ff_vive_fir_##tag##_fill(uint64_t, uint64_t, uint64_t); \
    bool ff_vive_fir_##tag##_free(uint64_t); \
    bool ff_vive_fir_##tag##_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool ff_vive_fir_##tag##_format(uint64_t, uint64_t, uint64_t *); \
    bool ff_vive_fir_##tag##_layout(uint64_t, uint64_t *); \
    bool ff_vive_fir_##tag##_rate(uint64_t, uint64_t *); \
    bool vive_##tag##_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                               uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vive_##tag##_formats(uint64_t, uint64_t, uint64_t *); \
    bool vive_##tag##_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t)
#endif
