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

bool ff_vive_spectral_stats_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_spectral_stats_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_spectral_stats_allocate_channel(uint64_t, uint64_t, uint64_t *);
bool ff_vive_spectral_stats_analyze(uint64_t, uint64_t, uint64_t);
bool ff_vive_spectral_stats_back_status(uint64_t, uint64_t *);
bool ff_vive_spectral_stats_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_spectral_stats_copy_props(uint64_t, uint64_t, uint64_t *);
bool ff_vive_spectral_stats_copy_samples(uint64_t, uint64_t, uint64_t *);
bool ff_vive_spectral_stats_execute(uint64_t, uint64_t, uint64_t);
bool ff_vive_spectral_stats_finish(uint64_t, uint64_t, uint64_t);
bool ff_vive_spectral_stats_forward(uint64_t, uint64_t, uint64_t *);
bool ff_vive_spectral_stats_free_channel(uint64_t, uint64_t);
bool ff_vive_spectral_stats_free_storage(uint64_t);
bool ff_vive_spectral_stats_history(uint64_t);
bool ff_vive_spectral_stats_prepare(uint64_t, uint64_t, uint64_t);
bool ff_vive_spectral_stats_queued(uint64_t, uint64_t *);
bool ff_vive_spectral_stats_ready(uint64_t);
bool ff_vive_spectral_stats_release(uint64_t);
bool ff_vive_spectral_stats_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_spectral_stats_request(uint64_t);
bool ff_vive_spectral_stats_stop(uint64_t, uint64_t);
bool ff_vive_spectral_stats_tables(uint64_t);
bool ff_vive_spectral_stats_transform(uint64_t, uint64_t);
bool ff_vive_spectral_stats_wanted(uint64_t, uint64_t *);
bool ff_vive_spectral_stats_window(uint64_t, uint64_t *);
bool ff_vive_spectral_stats_writable(uint64_t, uint64_t *);
bool ff_vive_spectral_stats_write_tag(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
#endif
