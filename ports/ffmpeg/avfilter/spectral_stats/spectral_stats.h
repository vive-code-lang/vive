/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPECTRAL_STATS_H
#define VIVE_FFMPEG_SPECTRAL_STATS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_spectral_stats_config(uint64_t context, uint64_t channels, uint64_t oom, uint64_t invalid,
                                uint64_t *status);
bool vive_spectral_stats_uninit(uint64_t context, uint64_t channels);
bool vive_spectral_stats_slice(uint64_t context, uint64_t input, uint64_t channels, uint64_t index,
                               uint64_t jobs);
bool vive_spectral_stats_activate(uint64_t context, uint64_t hop, uint64_t channels, uint64_t threads,
                                  uint64_t oom, uint64_t not_ready, uint64_t *status);
bool vive_spectral_stats_window(uint8_t *coefficients, size_t coefficients_bytes, uint64_t kind,
                                uint64_t requested, uint64_t big, uint64_t *hop, uint64_t *overlap);
bool vive_spectral_stats_prepare(const uint8_t *input, size_t input_bytes, const uint8_t *coefficients,
                                 size_t coefficients_bytes, uint8_t *history, size_t history_bytes,
                                 uint8_t *transform, size_t transform_bytes, uint64_t hop, uint64_t big);
bool vive_spectral_stats_analyze(const uint8_t *transform, size_t transform_bytes, const uint8_t *previous,
                                 size_t previous_bytes, uint8_t *current, size_t current_bytes,
                                 uint8_t *stats, size_t stats_bytes, uint64_t size, uint64_t rate,
                                 uint64_t mask, uint64_t big);
bool vive_spectral_stats_report(uint64_t output, uint64_t channel, const uint8_t *stats, size_t stats_bytes,
                                uint64_t mask, uint64_t big);

bool vss_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vss_allocate(uint64_t, uint64_t, uint64_t *);
bool vss_allocate_channel(uint64_t, uint64_t, uint64_t *);
bool vss_analyze(uint64_t, uint64_t, uint64_t);
bool vss_back_status(uint64_t, uint64_t *);
bool vss_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vss_copy_props(uint64_t, uint64_t, uint64_t *);
bool vss_copy_samples(uint64_t, uint64_t, uint64_t *);
bool vss_execute(uint64_t, uint64_t, uint64_t);
bool vss_finish(uint64_t, uint64_t, uint64_t);
bool vss_forward(uint64_t, uint64_t, uint64_t *);
bool vss_free_channel(uint64_t, uint64_t);
bool vss_free_storage(uint64_t);
bool vss_history(uint64_t);
bool vss_prepare(uint64_t, uint64_t, uint64_t);
bool vss_queued(uint64_t, uint64_t *);
bool vss_ready(uint64_t);
bool vss_release(uint64_t);
bool vss_report(uint64_t, uint64_t, uint64_t);
bool vss_request(uint64_t);
bool vss_stop(uint64_t, uint64_t);
bool vss_tables(uint64_t);
bool vss_transform(uint64_t, uint64_t);
bool vss_wanted(uint64_t, uint64_t *);
bool vss_window(uint64_t, uint64_t *);
bool vss_writable(uint64_t, uint64_t *);
bool vss_write_tag(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
#endif
