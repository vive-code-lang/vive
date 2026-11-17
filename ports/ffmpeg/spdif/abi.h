/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IEC61937_ABI_H
#define VIVE_IEC61937_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "dts.h"
#include "mat.h"

bool vive_spdif_codec_aac(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t *result);
bool vive_spdif_codec_ac3(uint64_t x0, const uint8_t *p1, size_t n1);
bool vive_spdif_codec_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3);
bool vive_spdif_codec_eac3(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_spdif_codec_mpeg(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t *result);
bool vive_spdif_input_flags(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_spdif_input_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_spdif_input_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_spdif_output_close(uint64_t x0);
bool vive_spdif_output_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_spdif_output_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_spdif_swap(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_spdif_swap_within(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_spdif_wire_shape(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2);

bool ff_vive_iec_begin(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_bitrate(uint64_t, uint64_t);
bool ff_vive_iec_byte(uint64_t, uint64_t *);
bool ff_vive_iec_codec_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_eac_append(uint64_t, uint64_t);
bool ff_vive_iec_eac_publish(uint64_t, uint64_t);
bool ff_vive_iec_eac_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_eac_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_eac_update(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_encode(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_envelope(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_eof(uint64_t, uint64_t *);
bool ff_vive_iec_header_values(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_input_warning(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_mat_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_mode(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_new_stream(uint64_t, uint64_t *);
bool ff_vive_iec_out_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_output_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_packet_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_packet_pos(uint64_t, uint64_t);
bool ff_vive_iec_packet_read(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_packet_shape(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_iec_packet_swap(uint64_t);
bool ff_vive_iec_padding(uint64_t, uint64_t);
bool ff_vive_iec_period(uint64_t, uint64_t);
bool ff_vive_iec_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_rates(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_release(uint64_t, uint64_t);
bool ff_vive_iec_select(uint64_t, uint64_t);
bool ff_vive_iec_skip(uint64_t, uint64_t);
bool ff_vive_iec_stream_format(uint64_t, uint64_t, uint64_t);
bool ff_vive_iec_streams(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iec_swap_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iec_swap_words(uint64_t);
bool ff_vive_iec_tell(uint64_t, uint64_t *);
bool ff_vive_iec_type(uint64_t, uint64_t);
bool ff_vive_iec_u16(uint64_t, uint64_t *);
bool ff_vive_iec_usage(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_iec_write(uint64_t, uint64_t, uint64_t);
#endif
