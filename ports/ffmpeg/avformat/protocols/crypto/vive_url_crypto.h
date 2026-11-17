/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_CRYPTO_H
#define FFMPEG_VIVE_URL_CRYPTO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_crypto_close(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_crypto_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_crypto_read(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_crypto_restart(uint64_t, uint64_t *, uint64_t *);
bool vive_url_crypto_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_url_crypto_write(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_crypto_alloc(uint64_t, uint64_t);
bool ff_vive_crypto_clear_eof(uint64_t);
bool ff_vive_crypto_close_resources(uint64_t);
bool ff_vive_crypto_decrypt(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_crypto_default(uint64_t, uint64_t);
bool ff_vive_crypto_discard(uint64_t, uint64_t, uint64_t *);
bool ff_vive_crypto_encrypt(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_crypto_final_block(uint64_t, const uint8_t *, size_t);
bool ff_vive_crypto_flush(uint64_t, uint64_t, uint64_t *);
bool ff_vive_crypto_flush_final(uint64_t, uint64_t *);
bool ff_vive_crypto_init(uint64_t, uint64_t, uint64_t *);
bool ff_vive_crypto_inner_streamed(uint64_t, uint64_t *);
bool ff_vive_crypto_key_notice(uint64_t, uint64_t, uint64_t);
bool ff_vive_crypto_lengths(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_crypto_open_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_crypto_open_notice(uint64_t, uint64_t);
bool ff_vive_crypto_position(uint64_t, uint64_t);
bool ff_vive_crypto_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_crypto_reserve(uint64_t, uint64_t);
bool ff_vive_crypto_reset_buffers(uint64_t);
bool ff_vive_crypto_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_crypto_seek_notice(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_crypto_streamed(uint64_t, uint64_t);
#endif
