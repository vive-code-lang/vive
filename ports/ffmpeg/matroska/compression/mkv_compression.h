/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_COMPRESSION_H
#define VIVE_MKV_COMPRESSION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_compression_decode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_compression_join(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_mkv_compression_zero(uint8_t *, size_t);

bool ff_vive_mkv_comp_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_comp_end(uint64_t, uint64_t);
bool ff_vive_mkv_comp_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_comp_header(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_comp_init(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_comp_log(uint64_t);
bool ff_vive_mkv_comp_prefix(uint64_t, uint64_t);
bool ff_vive_mkv_comp_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_comp_release(uint64_t);
bool ff_vive_mkv_comp_step(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool vive_mkv_compression_track(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_enc_log(uint64_t, uint64_t);
bool ff_vive_mkv_enc_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_enc_key(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_enc_reset_scope(uint64_t);
bool ff_vive_mkv_enc_decode(uint64_t, uint64_t *);
bool ff_vive_mkv_enc_erase(uint64_t);
bool ff_vive_mkv_enc_changed(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_enc_unref(uint64_t);
bool ff_vive_mkv_enc_adopt(uint64_t, uint64_t *);
bool ff_vive_mkv_enc_free(uint64_t);
bool ff_vive_mkv_enc_schedule(uint64_t, uint64_t);
#endif
