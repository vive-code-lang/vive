/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ENCRYPTION_H
#define VIVE_ENCRYPTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_enc_packet_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_packet_drop(uint64_t);
bool vive_enc_clone(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_packet_size(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_packet_read(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_packet_write(uint8_t *, size_t, uint64_t);
bool vive_enc_init_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_init_drop(uint64_t);
bool vive_enc_init_size(uint64_t, uint64_t *, uint64_t *);
bool vive_enc_init_read(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_enc_init_write(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_enc_copy_bytes(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_enc_subsamples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_enc_array(uint64_t, uint64_t, uint64_t *);
bool ff_vive_enc_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_enc_init_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_enc_key_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_enc_link(uint64_t, uint64_t);
bool ff_vive_enc_load(uint64_t, uint8_t *, size_t);
bool ff_vive_enc_pack_subs(uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_enc_packet_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_enc_pattern(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_enc_put_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_enc_put_key(uint64_t, uint64_t, uint64_t);
bool ff_vive_enc_put_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_enc_release(uint64_t);
bool ff_vive_enc_store(uint64_t, const uint8_t *, size_t);
bool ff_vive_enc_unpack_subs(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_enc_zero(uint64_t, uint64_t *);

#endif
