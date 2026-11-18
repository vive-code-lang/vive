/* SPDX-License-Identifier: BSD-2-Clause; see COPYING.rnnoise. */
#ifndef VIVE_RNN_DENOISE_H
#define VIVE_RNN_DENOISE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rn_activate(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_rn_bands(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rn_cepstra(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_rn_channel(uint64_t x0, uint64_t x1);
bool vive_rn_correlations(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rn_dct_scale(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_fft_pack(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3);
bool vive_rn_fft_real(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_gain_apply(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_gain_smooth(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_highpass(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rn_interpolate(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_log_bands(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_rn_mix(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6);
bool vive_rn_pitch_coeff(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5);
bool vive_rn_pitch_combine(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rn_pitch_norm(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rn_slice(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_rn_tables(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_rn_window(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_rnnoise_model_read(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_rnnoise_model_release(uint64_t x0);

bool vrn_model_get(uint64_t raw, uint64_t *out);
bool vrn_model_unget(uint64_t raw, uint64_t c);
bool vrn_model_new(uint64_t *out);
bool vrn_layer_put(uint64_t raw, uint64_t i, uint64_t inputs, uint64_t neurons, uint64_t activation);
bool vrn_weights_new(uint64_t raw, uint64_t i, uint64_t kind, uint64_t count);
bool vrn_weight_put(uint64_t raw, uint64_t layer, uint64_t kind, uint64_t index, uint64_t bits);
bool vrn_weights_free(uint64_t raw, uint64_t index, uint64_t kind);
bool vrn_model_free(uint64_t raw);
bool vrn_highpass(uint64_t h);
bool vrn_join_audio(uint64_t h);
bool vrn_period(uint64_t h);
bool vrn_window_spectrum(uint64_t h, uint64_t which);
bool vrn_band_power(uint64_t h, uint64_t which);
bool vrn_normalize_corr(uint64_t h);
bool vrn_dct(uint64_t h, uint64_t which);
bool vrn_log_bands(uint64_t h, uint64_t *quiet);
bool vrn_cepstra(uint64_t h);
bool vrn_network(uint64_t h);
bool vrn_pitch_coeff(uint64_t h);
bool vrn_interp(uint64_t h, uint64_t gains);
bool vrn_add_pitch(uint64_t h);
bool vrn_pitch_norm(uint64_t h);
bool vrn_scale_spectrum(uint64_t h);
bool vrn_smooth_gains(uint64_t h);
bool vrn_synthesize(uint64_t h);
bool vrn_mix_output(uint64_t h);
bool vrn_downstream(uint64_t h, uint64_t *code);
bool vrn_stop(uint64_t h, uint64_t code);
bool vrn_consume(uint64_t h, uint64_t n, uint64_t *code, uint64_t *ptr);
bool vrn_frame_new(uint64_t h, uint64_t n, uint64_t *ptr);
bool vrn_copy_props(uint64_t in, uint64_t out);
bool vrn_frame_free(uint64_t h);
bool vrn_frame_send(uint64_t h, uint64_t out, uint64_t *code);
bool vrn_input_status(uint64_t h, uint64_t *code, uint64_t *stamp);
bool vrn_set_status(uint64_t h, uint64_t code, uint64_t pts);
bool vrn_wanted(uint64_t h, uint64_t *out);
bool vrn_request(uint64_t h);
bool vrn_run_channel(uint64_t h, uint64_t i);
bool vrn_execute(uint64_t h, uint64_t in, uint64_t out, uint64_t jobs);
#endif
