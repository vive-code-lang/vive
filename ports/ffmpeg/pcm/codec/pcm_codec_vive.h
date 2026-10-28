/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_CODEC_H
#define VIVE_PCM_CODEC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_pcm_codec_kind(uint64_t, uint64_t *);
bool vive_pcm_codec_init(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_pcm_codec_bytes(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pcm_codec_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *);

bool ff_vive_codec_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_codec_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_codec_publish(uint64_t);
bool ff_vive_codec_discard(uint64_t);
bool ff_vive_codec_refuse(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
