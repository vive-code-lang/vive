/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DECORRELATE_H
#define VIVE_FFMPEG_DECORRELATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_decorrelate_config(uint8_t *rng, size_t rng_len, uint8_t *workspace, size_t workspace_len,
        uint8_t *digest, size_t digest_len, uint64_t ctx, uint64_t seed, uint64_t channels,
        uint64_t stages, uint64_t rate, uint64_t big, uint64_t oom, uint64_t *status);
bool vive_decorrelate_stage(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
        uint8_t *mx, size_t mx_len, uint8_t *my, size_t my_len, uint64_t pos, uint64_t b0,
        uint64_t b1, uint64_t a0, uint64_t a1, uint64_t big, uint64_t *next);
bool vive_decorrelate_slice(uint64_t ctx, uint64_t work, uint64_t channels, uint64_t stages,
        uint64_t slice, uint64_t count);
bool vive_decorrelate_frame(uint64_t ctx, uint64_t input, uint64_t writable, uint64_t channels,
        uint64_t threads, uint64_t oom, uint64_t *status);
bool vive_decorrelate_uninit(uint64_t ctx, uint64_t channels, uint64_t stages, uint64_t allocated);

bool vdc_random_seed(uint64_t ctx, uint64_t *seed);
bool vdc_allocate_table(uint64_t ctx, uint64_t channels);
bool vdc_allocate_stage(uint64_t ctx, uint64_t channel, uint64_t stage, uint64_t length,
                        uint64_t b0, uint64_t b1, uint64_t a1);
bool vdc_release_stage(uint64_t ctx, uint64_t channel, uint64_t stage);
bool vdc_release_table(uint64_t ctx);
bool vdc_run_stage(uint64_t ctx, uint64_t work, uint64_t channel, uint64_t stage);
bool vdc_execute(uint64_t ctx, uint64_t input, uint64_t output, uint64_t jobs);
bool vdc_new_frame(uint64_t ctx, uint64_t input, uint64_t *raw);
bool vdc_free_frame(uint64_t raw);
bool vdc_send_frame(uint64_t ctx, uint64_t raw, uint64_t *status);
#endif
