/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef VIVE_FFMPEG_HDCD_H
#define VIVE_FFMPEG_HDCD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vhd_layouts(uint64_t query, uint64_t *why);
bool vhd_formats(uint64_t query, uint64_t output, uint64_t first, uint64_t second, uint64_t third, uint64_t fourth, uint64_t count, uint64_t *why);
bool vhd_rates(uint64_t query, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint64_t *why);
bool vhd_alloc(uint64_t ctx, uint64_t count, uint64_t *raw, uint64_t *why);
bool vhd_properties(uint64_t ctx, uint64_t input, uint64_t output, uint64_t *why);
bool vhd_unpack_plane(uint64_t input, uint64_t output, uint64_t plane, uint64_t count, uint64_t width, uint64_t bits, uint64_t start, uint64_t stride);
bool vhd_decode(uint64_t ctx, uint64_t output, uint64_t count, uint64_t channels, uint64_t bits, uint64_t mode, uint64_t force, uint64_t paired);
bool vhd_free(uint64_t raw);
bool vhd_send(uint64_t ctx, uint64_t raw, uint64_t *why);
bool vhd_disable_conversion(uint64_t ctx);
bool vhd_config_before(uint64_t context, uint64_t requested, uint64_t actual, uint64_t rate);
bool vhd_config_after(uint64_t context, uint64_t cdt, uint64_t reset, uint64_t channels, uint64_t paired, uint64_t active);
bool vhd_packet_error(uint64_t ctx, uint64_t kind, uint64_t bits, uint64_t counter);
bool vhd_mismatch(uint64_t ctx, uint64_t counter, uint64_t a, uint64_t b, uint64_t last);
bool vhd_channel_stats(uint64_t ctx, uint64_t ch, uint64_t a, uint64_t b, uint64_t c, uint64_t pe, uint64_t tf, uint64_t almost, uint64_t bad, uint64_t unmatched, uint64_t expired);
bool vhd_gain_stat(uint64_t ctx, uint64_t ch, uint64_t level, uint64_t count);
bool vhd_packet_stats(uint64_t ctx, uint64_t kind, uint64_t count);
bool vhd_detection(uint64_t ctx, uint64_t found, uint64_t peak, uint64_t maxgain, uint64_t transient, uint64_t errors);

bool vive_hdcd_init(uint64_t ctx, uint8_t *state, size_t size, uint64_t disable_conversion);
bool vive_hdcd_config(uint64_t ctx, uint8_t *state, size_t size, uint64_t width, uint64_t channels,
                      uint64_t rate, uint64_t bits, uint64_t stereo, uint64_t cdt_ms,
                      uint64_t *effective_bits, uint64_t *effective_stereo);
bool vive_hdcd_summary(uint64_t ctx, const uint8_t *state, size_t size);
bool vive_hdcd_query(uint64_t query, uint64_t *status);
bool vive_hdcd_frame(uint64_t ctx, uint64_t input, uint64_t samples, uint64_t channels, uint64_t width,
                     uint64_t planar, uint64_t bits, uint64_t mode, uint64_t force, uint64_t stereo,
                     uint64_t *status);
bool vive_hdcd_process(uint64_t ctx, uint8_t *state, size_t size, uint8_t *samples, size_t bytes,
                       uint64_t count, uint64_t channels, uint64_t bits, uint64_t mode,
                       uint64_t force, uint64_t stereo, uint64_t big);
bool vive_hdcd_unpack(const uint8_t *input, size_t input_bytes, uint8_t *output, size_t output_bytes,
                      uint64_t count, uint64_t width, uint64_t bits, uint64_t start,
                      uint64_t stride, uint64_t big);

#endif
