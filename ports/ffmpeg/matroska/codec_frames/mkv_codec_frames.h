/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_CODEC_FRAMES_H
#define VIVE_MKV_CODEC_FRAMES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_codec_clear_buffer(uint8_t *, size_t);
bool vive_mkv_codec_copy_field(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_mkv_codec_prores(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mkv_codec_prores_bytes(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_mkv_codec_real(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_codec_wavpack(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mkv_codec_webvtt(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_codec_wv_piece(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_mkv_codec_clear(uint64_t);
bool ff_vive_mkv_codec_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_codec_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_codec_pad(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_codec_piece(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_mkv_codec_prores(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_mkv_codec_put(uint64_t, uint64_t *);
bool ff_vive_mkv_codec_release(uint64_t);
bool ff_vive_mkv_codec_version(uint64_t, uint64_t *);
bool ff_vive_mkv_real_copy(uint64_t, const uint8_t *, size_t);
bool ff_vive_mkv_real_counts(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_real_log(uint64_t, uint64_t);
bool ff_vive_mkv_real_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_real_sipr(uint64_t);
bool ff_vive_mkv_real_stamp(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_real_time(uint64_t, uint64_t);
bool ff_vive_mkv_text_slice(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_mkv_text_stamp(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
