/* SPDX-License-Identifier: BSD-2-Clause */
#ifndef FF_VIVE_ARNNDN_NETWORK_H
#define FF_VIVE_ARNNDN_NETWORK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_arnndn_network(
    const uint8_t *shapes, size_t shapes_bytes,
    const uint8_t *input_bias, size_t input_bias_bytes,
    const uint8_t *input_weights, size_t input_weights_bytes,
    const uint8_t *vad_bias, size_t vad_bias_bytes,
    const uint8_t *vad_weights, size_t vad_weights_bytes,
    const uint8_t *vad_recurrent, size_t vad_recurrent_bytes,
    const uint8_t *probability_bias, size_t probability_bias_bytes,
    const uint8_t *probability_weights, size_t probability_weights_bytes,
    const uint8_t *noise_bias, size_t noise_bias_bytes,
    const uint8_t *noise_weights, size_t noise_weights_bytes,
    const uint8_t *noise_recurrent, size_t noise_recurrent_bytes,
    const uint8_t *denoise_bias, size_t denoise_bias_bytes,
    const uint8_t *denoise_weights, size_t denoise_weights_bytes,
    const uint8_t *denoise_recurrent, size_t denoise_recurrent_bytes,
    const uint8_t *gain_bias, size_t gain_bias_bytes,
    const uint8_t *gain_weights, size_t gain_weights_bytes,
    const uint8_t *features, size_t features_bytes,
    uint8_t *vad_state, size_t vad_state_bytes,
    uint8_t *noise_state, size_t noise_state_bytes,
    uint8_t *denoise_state, size_t denoise_state_bytes,
    uint8_t *gains, size_t gains_bytes,
    uint8_t *vad, size_t vad_bytes,
    uint8_t *workspace, size_t workspace_bytes,
    uint64_t cpu_features, uint64_t big_endian);
#endif
