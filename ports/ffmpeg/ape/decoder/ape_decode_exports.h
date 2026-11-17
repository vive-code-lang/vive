/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_APE_DECODE_EXPORTS_H
#define VIVE_APE_DECODE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ape_decoder_open(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool vive_ape_decoder_close(uint64_t x0);
bool vive_ape_decoder_flush(uint64_t x0);
bool vive_ape_decoder_receive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t *result);
bool vive_ape_packet_extent(uint64_t x0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_ape_packet_header(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_ape_entropy_group(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9);
bool vive_ape_reset_filter(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2);
bool vive_ape_nn_filter(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1);
bool vive_ape_predict_init(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2);
bool vive_ape_predict_legacy(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8);
bool vive_ape_predict_3930(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5);
bool vive_ape_predict_3950_mono(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3);
bool vive_ape_predict_3950_stereo(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool vive_ape_output_plane(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_ape_decorrelate(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3);
bool vive_ape_pcm_crc(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_ape_pseudo_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);


bool ff_vive_ape_3930(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_3950_mono(uint64_t, uint64_t);
bool ff_vive_ape_3950_stereo(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ape_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ape_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_crc(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ape_data_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ape_data_free(uint64_t);
bool ff_vive_ape_decorrelate(uint64_t, uint64_t);
bool ff_vive_ape_depth(uint64_t, uint64_t);
bool ff_vive_ape_duplicate(uint64_t, uint64_t);
bool ff_vive_ape_entropy(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_filter_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ape_filter_free(uint64_t, uint64_t);
bool ff_vive_ape_filter_reset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_format(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_frame_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ape_frame_drop(uint64_t);
bool ff_vive_ape_got(uint64_t, uint64_t);
bool ff_vive_ape_init_frame(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_layout(uint64_t, uint64_t);
bool ff_vive_ape_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_mode(uint64_t, uint64_t);
bool ff_vive_ape_nn(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_old(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_ape_packet_header(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ape_plane_free(uint64_t, uint64_t);
bool ff_vive_ape_remaining(uint64_t, uint64_t);
bool ff_vive_ape_save_crc(uint64_t, uint64_t);
#endif
