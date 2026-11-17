/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALAC_ENCODER_EXPORTS_H
#define VIVE_ALAC_ENCODER_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_alac_enc_model_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_enc_estimated(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_alac_choose_model(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_enc_analysis_end(uint64_t);
bool ff_vive_alac_enc_analysis_keep(uint64_t);
bool ff_vive_alac_enc_analysis_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_bind(uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_enc_coefficients(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_enc_cookie_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_cookie_attach(uint64_t, uint64_t);
bool ff_vive_alac_enc_cookie_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_enc_cookie_free(uint64_t);
bool ff_vive_alac_enc_descriptor(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_end(uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_fixed(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_enc_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_low(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_order_error(uint64_t);
bool ff_vive_alac_enc_packet_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_packet_free(uint64_t);
bool ff_vive_alac_enc_packet_publish(uint64_t, uint64_t);
bool ff_vive_alac_enc_packet_write(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_enc_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_enc_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_enc_rice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_enc_stereo(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_enc_verbatim(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_alac_element_header(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_alac_encode_cookie(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);
bool vive_alac_encode_groups(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result0, uint64_t *result1);
bool vive_alac_encode_predict(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_alac_encode_residuals(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_alac_encoder_close(uint64_t x0);
bool vive_alac_encoder_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t *result);
bool vive_alac_encoder_send(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_alac_end_packet(uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_alac_fixed_coefficients(uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1);
bool vive_alac_prepare_samples(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_alac_stereo_header(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_alac_stereo_mode(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result0, uint64_t *result1);
bool vive_alac_verbatim_samples(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_alac_write_coefficients(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_alac_write_low(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
#endif
