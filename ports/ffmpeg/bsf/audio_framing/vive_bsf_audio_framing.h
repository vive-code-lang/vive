/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BSF_AUDIO_FRAMING_H
#define VIVE_BSF_AUDIO_FRAMING_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bsf_ahx_init(uint64_t);
bool vive_bsf_ahx_packet(uint64_t, uint64_t, uint64_t *);
bool vive_bsf_ahx_pad(uint8_t *, size_t, uint64_t);
bool vive_bsf_opus_init(uint8_t *, size_t, uint64_t);
bool vive_bsf_opus_packet(uint64_t, uint64_t, uint64_t *);

bool ff_vive_audio_bsf_receive(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ahx_set_mp2(uint64_t);
bool ff_vive_ahx_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ahx_pad(uint64_t, uint64_t);
bool ff_vive_ahx_unref(uint64_t);

#endif
