/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OSS_H
#define VIVE_OSS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_oss_bytes_used(uint64_t, uint64_t);
bool ff_vive_oss_choose(uint64_t, uint64_t);
bool ff_vive_oss_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_oss_close_fd(uint64_t);
bool ff_vive_oss_commit(uint64_t, uint64_t, uint64_t);
bool ff_vive_oss_input_connect(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_output_connect(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_describe(uint64_t, uint64_t);
bool ff_vive_oss_discard(uint64_t);
bool ff_vive_oss_input_disconnect(uint64_t);
bool ff_vive_oss_output_disconnect(uint64_t);
bool ff_vive_oss_fd(uint64_t, uint64_t *);
bool ff_vive_oss_flush(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_initialize(uint64_t);
bool ff_vive_oss_invert(uint64_t);
bool ff_vive_oss_length(uint64_t, uint64_t *);
bool ff_vive_oss_new_stream(uint64_t, uint64_t *);
bool ff_vive_oss_nonblock(uint64_t, uint64_t, uint64_t);
bool ff_vive_oss_open_fd(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_params(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_oss_rate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_oss_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_receive(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_set_format(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_set_length(uint64_t, uint64_t);
bool ff_vive_oss_stereo(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_store(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_oss_stream_params(uint64_t);
bool ff_vive_oss_supported(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oss_timestamp(uint64_t, uint64_t);
bool ff_vive_oss_unsupported(uint64_t);
bool vive_oss_close(uint64_t x0, uint64_t *result);
bool vive_oss_flip(uint8_t *p0, size_t n0);
bool vive_oss_format(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_oss_input_close(uint64_t x0, uint64_t *result);
bool vive_oss_input_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_oss_input_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_oss_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_oss_output_close(uint64_t x0, uint64_t *result);
bool vive_oss_output_open(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_oss_output_packet(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
#endif
