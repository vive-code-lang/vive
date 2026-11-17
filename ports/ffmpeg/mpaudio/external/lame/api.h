/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_LAME_API_H
#define VIVE_MPA_LAME_API_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vive_lm_plane_free(uint64_t, uint64_t);
bool ff_vive_lm_buffer_free(uint64_t);
bool ff_vive_lm_dsp_free(uint64_t);
bool ff_vive_lm_queue_close(uint64_t);
bool ff_vive_lm_release(uint64_t);
bool vive_mpa_lame_close(uint64_t x0);
bool ff_vive_lm_buffer(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lm_queue_alloc(uint64_t, uint64_t *);
bool ff_vive_lm_flush(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_short(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_int(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lm_scale(uint64_t, uint64_t, uint64_t);
bool ff_vive_lm_float(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_used(uint64_t, uint64_t);
bool ff_vive_lm_realloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_capacity(uint64_t, uint64_t);
bool ff_vive_lm_queue_add(uint64_t, uint64_t *);
bool ff_vive_lm_header(uint64_t, uint64_t *);
bool ff_vive_lm_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_move(uint64_t, uint64_t, uint64_t);
bool ff_vive_lm_queue_remove(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_from_time(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_side(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_side_word(uint64_t, uint64_t, uint64_t);
bool ff_vive_lm_delay_sent(uint64_t, uint64_t);
bool vive_mpa_lame_encode(uint64_t writer, uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint8_t *p15, size_t n15, uint64_t *result0, uint64_t *result1);
bool ff_vive_lm_create(uint64_t, uint64_t *);
bool ff_vive_lm_channels(uint64_t, uint64_t);
bool ff_vive_lm_mode(uint64_t, uint64_t);
bool ff_vive_lm_in_rate(uint64_t, uint64_t);
bool ff_vive_lm_out_rate(uint64_t, uint64_t);
bool ff_vive_lm_quality(uint64_t, uint64_t);
bool ff_vive_lm_vbr(uint64_t, uint64_t);
bool ff_vive_lm_vbr_quality(uint64_t, uint64_t);
bool ff_vive_lm_abr(uint64_t, uint64_t);
bool ff_vive_lm_brate(uint64_t, uint64_t);
bool ff_vive_lm_lowpass(uint64_t, uint64_t);
bool ff_vive_lm_write_tag(uint64_t, uint64_t);
bool ff_vive_lm_no_reservoir(uint64_t, uint64_t);
bool ff_vive_lm_copyright(uint64_t, uint64_t);
bool ff_vive_lm_original(uint64_t, uint64_t);
bool ff_vive_lm_configure(uint64_t, uint64_t *);
bool ff_vive_lm_delay(uint64_t, uint64_t *);
bool ff_vive_lm_queue_init(uint64_t, uint64_t);
bool ff_vive_lm_frame_size(uint64_t, uint64_t *);
bool ff_vive_lm_remember_size(uint64_t, uint64_t);
bool ff_vive_lm_alloc_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lm_dsp(uint64_t, uint64_t, uint64_t *);
bool vive_mpa_lame_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t *result);
bool vive_mpa_lame_scale(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3);
#endif
