/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_RTMPE_H
#define FFMPEG_VIVE_RTMPE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rtmp_digest_pos(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmp_digest(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmpe_hmac_open(const uint8_t *, size_t, uint64_t *);
bool ff_vive_rtmpe_hmac_feed(uint64_t, const uint8_t *, size_t);
bool ff_vive_rtmpe_hmac_close(uint64_t, uint8_t *, size_t);
bool vive_rtmp_dh_release(uint64_t);
bool vive_rtmp_dh_init(uint64_t, uint64_t *);
bool vive_rtmp_dh_generate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmp_dh_public(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rtmp_dh_shared(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dh_get(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dh_bn_free(uint64_t);
bool ff_vive_dh_free(uint64_t);
bool ff_vive_dh_new(uint64_t, uint64_t *);
bool ff_vive_dh_bn_new(uint64_t *);
bool ff_vive_dh_set(uint64_t, uint64_t, uint64_t);
bool ff_vive_dh_group(uint64_t, uint64_t *);
bool ff_vive_dh_word(uint64_t, uint64_t);
bool ff_vive_dh_size(uint64_t, uint64_t *);
bool ff_vive_dh_random(uint64_t, uint64_t);
bool ff_vive_dh_pow(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dh_compare(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dh_copy(uint64_t, uint64_t);
bool ff_vive_dh_decrement(uint64_t);
bool ff_vive_dh_one(uint64_t, uint64_t *);
bool ff_vive_dh_export(uint64_t, uint8_t *, size_t);
bool ff_vive_dh_import(const uint8_t *, size_t, uint64_t *);
bool vive_rtmpe_generate(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rtmpe_session_keys(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmpe_signature(uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool ff_vive_rtmpe_new_dh(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmpe_generate(uint64_t, uint64_t *);
bool ff_vive_rtmpe_write_key(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_rtmpe_shared(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_rtmpe_rc4_key(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_rtmpe_xtea(const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_rtmpe_blowfish(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_url_rtmpe_close(uint64_t);
bool vive_url_rtmpe_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rtmpe_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rtmpe_write(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmpe_advance(uint64_t);
bool ff_vive_rtmpe_release(uint64_t);
bool ff_vive_rtmpe_close(uint64_t);
bool ff_vive_rtmpe_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmpe_nonblock(uint64_t, uint64_t);
bool ff_vive_rtmpe_read(uint64_t, uint64_t *);
bool ff_vive_rtmpe_rc4(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmpe_write(uint64_t, uint64_t *);
bool ff_vive_rtmpe_reserve(uint64_t, uint64_t *);
bool ff_vive_rtmpe_skip(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmpe_ready(uint64_t);
#endif
