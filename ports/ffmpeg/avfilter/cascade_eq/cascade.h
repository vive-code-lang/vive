/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CASCADE_EQ_H
#define VIVE_FFMPEG_CASCADE_EQ_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cascade_cut_config(uint8_t *taps, size_t bytes, uint8_t *qualities, size_t quality_bytes, uint64_t mode, uint64_t rate, uint64_t order,
                             uint64_t cutoff, uint64_t quality, uint64_t old_count, uint64_t big,
                             uint64_t *stages, uint64_t *bypass);
bool vive_cascade_tilt_config(uint8_t *taps, size_t bytes, uint64_t rate, uint64_t order,
                              uint64_t frequency, uint64_t width, uint64_t slope, uint64_t big);

typedef bool ViveCascadeRow(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
        const uint8_t *taps, size_t taps_len, uint8_t *history, size_t history_len,
        uint64_t stages, uint64_t level, uint64_t big);
typedef bool ViveCascadeSlice(uint64_t ctx, uint64_t work, uint64_t channels, uint64_t slice, uint64_t count);
typedef bool ViveCascadeFrame(uint64_t ctx, uint64_t input, uint64_t writable, uint64_t bypass,
        uint64_t channels, uint64_t threads, uint64_t oom, uint64_t *status);
typedef bool ViveCascadeCommand(uint64_t ctx, uint64_t cmd, uint64_t args, uint64_t res,
                                uint64_t len, uint64_t flags, uint64_t *status);

#define VIVE_CASCADE_DECL(kind) \
    ViveCascadeRow vive_cascade_##kind##_row_f32, vive_cascade_##kind##_row_f64; \
    ViveCascadeSlice vive_cascade_##kind##_slice; \
    ViveCascadeFrame vive_cascade_##kind##_frame; \
    ViveCascadeCommand vive_cascade_##kind##_command; \
    bool veq_##kind##_allocate(uint64_t, uint64_t, uint64_t *); \
    bool veq_##kind##_execute(uint64_t, uint64_t, uint64_t, uint64_t); \
    bool veq_##kind##_plane(uint64_t, uint64_t, uint64_t); \
    bool veq_##kind##_release(uint64_t); \
    bool veq_##kind##_send(uint64_t, uint64_t, uint64_t *); \
    bool veq_##kind##_apply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool veq_##kind##_reconfigure(uint64_t, uint64_t *)
VIVE_CASCADE_DECL(cut);
VIVE_CASCADE_DECL(tilt);
#undef VIVE_CASCADE_DECL
#endif
