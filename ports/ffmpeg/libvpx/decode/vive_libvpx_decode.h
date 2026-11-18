/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LIBVPX_DECODE_H
#define VIVE_LIBVPX_DECODE_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool ff_vive_vpx_cpu_count(uint64_t *);
bool ff_vive_vpx_dec_allocate(uint64_t, uint64_t *);
bool ff_vive_vpx_dec_alpha(uint64_t);
bool ff_vive_vpx_dec_destroy(uint64_t, uint64_t);
bool ff_vive_vpx_dec_external(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_format(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_image(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpx_dec_pool_drop(uint64_t);
bool ff_vive_vpx_dec_pool_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_pool_take(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_props(uint64_t, uint64_t *);
bool ff_vive_vpx_dec_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_vpx_dec_reject(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_resize(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_retain(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_dec_start(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vpx_dec_submit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_libvpx_decode_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_libvpx_decoder_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_libvpx_decoder_close(uint64_t, uint64_t);
bool vive_libvpx_decoder_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_libvpx_image_format(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
