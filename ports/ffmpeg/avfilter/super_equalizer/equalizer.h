/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SUPER_EQUALIZER_H
#define VIVE_FFMPEG_SUPER_EQUALIZER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_super_eq_init(uint64_t ctx, uint64_t oom, uint64_t *status);
bool vive_super_eq_weights(uint8_t *fact, size_t fact_len, uint64_t big, uint64_t *alpha, uint64_t *norm);
bool vive_super_eq_kernels(uint8_t *impulse, size_t impulse_len, const uint8_t *fact, size_t fact_len,
        const uint8_t *gains, size_t gains_len, const uint8_t *bands, size_t bands_len, uint64_t rate,
        uint64_t window, uint64_t alpha, uint64_t norm, uint64_t big);
bool vive_super_eq_input(const uint8_t *input, size_t bytes, uint8_t *scratch, size_t scratch_len);
bool vive_super_eq_mix(uint8_t *bins, size_t bins_len, const uint8_t *response, size_t response_len, uint64_t big);
bool vive_super_eq_overlap(const uint8_t *input, size_t bytes, uint8_t *history, size_t history_len,
        uint8_t *plane, size_t plane_len, uint64_t window, uint64_t size, uint64_t big);
bool vive_super_eq_activate(uint64_t ctx, uint64_t window, uint64_t channels, uint64_t oom,
        uint64_t not_ready, uint64_t *status);

bool vseq_init_tx(uint64_t ctx, uint64_t inverse, uint64_t size, uint64_t *result);
bool vseq_sizes(uint64_t ctx, uint64_t window, uint64_t size);
bool vseq_allocate(uint64_t ctx, uint64_t bank, uint64_t samples, uint64_t *present);
bool vseq_weights(uint64_t ctx);
bool vseq_output_status(uint64_t ctx, uint64_t *code);
bool vseq_set_input_status(uint64_t ctx, uint64_t code);
bool vseq_consume(uint64_t ctx, uint64_t window, uint64_t *result, uint64_t *frame);
bool vseq_acknowledge(uint64_t ctx, uint64_t *known, uint64_t *code, uint64_t *stamp);
bool vseq_set_output_status(uint64_t ctx, uint64_t code, uint64_t stamp);
bool vseq_wanted(uint64_t ctx, uint64_t *yes);
bool vseq_request(uint64_t ctx);
bool vseq_new(uint64_t ctx, uint64_t input, uint64_t *frame);
bool vseq_prepare(uint64_t ctx, uint64_t input, uint64_t channel);
bool vseq_transform(uint64_t ctx, uint64_t inverse);
bool vseq_mix(uint64_t ctx);
bool vseq_combine(uint64_t ctx, uint64_t output, uint64_t channel);
bool vseq_stamp(uint64_t input, uint64_t output);
bool vseq_free(uint64_t raw);
bool vseq_send(uint64_t ctx, uint64_t raw, uint64_t *status);
#endif
