/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AFFTDN_H
#define VIVE_FFMPEG_AFFTDN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "profile.h"
#include "spectrum.h"

bool vive_afftdn_bin_map(uint8_t *map, size_t map_bytes, uint64_t rate, uint64_t fft, uint64_t multiplier,
                         uint64_t big, uint64_t *bands);
bool vive_afftdn_spread(const uint8_t *map, size_t map_bytes, uint8_t *spread, size_t spread_bytes,
                        uint8_t *excitation, size_t excitation_bytes, uint8_t *prior, size_t prior_bytes,
                        uint64_t multiplier, uint64_t big);
bool vive_afftdn_smoothing(const uint8_t *map, size_t map_bytes, uint8_t *alpha, size_t alpha_bytes,
                           uint8_t *beta, size_t beta_bytes, uint64_t rate, uint64_t step, uint64_t fft,
                           uint64_t big);
bool vive_afftdn_window(uint8_t *window, size_t window_bytes, uint64_t fft, uint64_t big, uint64_t *weight,
                        uint64_t *floor, uint64_t *sample_floor);
bool vive_afftdn_config(uint64_t ctx, uint64_t channels, uint64_t rate, uint64_t oom, uint64_t *code);
bool vive_afftdn_release(uint64_t ctx, uint64_t channels);
bool vive_afftdn_activate(uint64_t ctx, uint64_t step, uint64_t not_ready, uint64_t oom, uint64_t *code);
bool vive_afftdn_slice(uint64_t ctx, uint64_t channels, uint64_t slice, uint64_t jobs);
bool vive_afftdn_command(uint64_t ctx, uint64_t channels, uint64_t sample_command);
bool vive_afftdn_shift_input(const uint8_t *samples, size_t samples_bytes, uint8_t *window, size_t window_bytes,
                             uint64_t advance);
bool vive_afftdn_output(const uint8_t *original, size_t original_bytes, uint8_t *signal, size_t signal_bytes,
                        uint8_t *out, size_t out_bytes, uint64_t advance, uint64_t width, uint64_t mode,
                        uint64_t big);

bool vdn_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdn_allocate(uint64_t, uint64_t, uint64_t *);
bool vdn_apply_options(uint64_t, uint64_t);
bool vdn_band_storage(uint64_t, uint64_t);
bool vdn_capture_block(uint64_t, uint64_t);
bool vdn_capture_commit(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdn_capture_finish(uint64_t, uint64_t);
bool vdn_capture_reset(uint64_t, uint64_t);
bool vdn_channel_profile(uint64_t, uint64_t, uint64_t *);
bool vdn_channel_storage(uint64_t, uint64_t, uint64_t *);
bool vdn_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdn_denoise(uint64_t, uint64_t);
bool vdn_downstream(uint64_t, uint64_t *);
bool vdn_execute(uint64_t, uint64_t);
bool vdn_finish(uint64_t, uint64_t, uint64_t);
bool vdn_free_channel(uint64_t, uint64_t);
bool vdn_free_global(uint64_t);
bool vdn_global_storage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdn_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
              uint64_t *, uint64_t *, uint64_t *);
bool vdn_map_bins(uint64_t, uint64_t *);
bool vdn_parameters(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdn_prepare_fft(uint64_t, uint64_t);
bool vdn_profile(uint64_t);
bool vdn_props(uint64_t, uint64_t);
bool vdn_queued(uint64_t, uint64_t *);
bool vdn_read_floor(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdn_ready(uint64_t);
bool vdn_release(uint64_t);
bool vdn_render(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdn_request(uint64_t);
bool vdn_send(uint64_t, uint64_t, uint64_t *);
bool vdn_shift(uint64_t, uint64_t, uint64_t);
bool vdn_spread(uint64_t, uint64_t);
bool vdn_stop(uint64_t, uint64_t);
bool vdn_store_floor(uint64_t, uint64_t, uint64_t);
bool vdn_synthesize(uint64_t, uint64_t);
bool vdn_time_constants(uint64_t);
bool vdn_transform(uint64_t, uint64_t, uint64_t);
bool vdn_wanted(uint64_t, uint64_t *);
bool vdn_window_storage(uint64_t);
bool vdn_window_weights(uint64_t);
bool vdn_writable(uint64_t, uint64_t *);
#endif
