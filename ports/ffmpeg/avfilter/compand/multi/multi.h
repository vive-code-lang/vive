/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MCOMPAND_H
#define VIVE_FFMPEG_MCOMPAND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mcompand_config(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mcompand_uninit(uint64_t, uint64_t);
bool vive_mcompand_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mcompand_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mcompand_crossover(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                             const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *);
bool vive_mcompand_samples(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_mcompand_accumulate(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool vmc_allocate_bands(uint64_t, uint64_t);
bool vmc_resolve_band(uint64_t, uint64_t, uint64_t *);
bool vmc_allocate_channels(uint64_t, uint64_t);
bool vmc_store_rates(uint64_t, uint64_t, uint64_t, uint64_t);
bool vmc_initial_level(uint64_t, uint64_t, uint64_t);
bool vmc_prepare_curve(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vmc_set_frequency(uint64_t, uint64_t);
bool vmc_prepare_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmc_prepare_delay(uint64_t, uint64_t, uint64_t);
bool vmc_finish(uint64_t, uint64_t, uint64_t);
bool vmc_diagnostic(uint64_t, uint64_t, uint64_t, uint64_t);
bool vmc_allocate_frame(uint64_t, uint64_t, uint64_t *);
bool vmc_free_frame(uint64_t);
bool vmc_forward(uint64_t, uint64_t, uint64_t *);
bool vmc_reuse_pts(uint64_t, uint64_t);
bool vmc_clear_scratch(uint64_t);
bool vmc_allocate_scratch(uint64_t, uint64_t, uint64_t);
bool vmc_set_capacity(uint64_t, uint64_t);
bool vmc_buffers(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vmc_band_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmc_split_planes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vmc_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vmc_accumulate(uint64_t, uint64_t, uint64_t, uint64_t);
bool vmc_free_band(uint64_t, uint64_t);
bool vmc_release_bands(uint64_t);
#endif
