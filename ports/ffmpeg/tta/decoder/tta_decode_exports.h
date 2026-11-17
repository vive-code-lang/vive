/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TTA_DECODE_EXPORTS_H
#define TTA_DECODE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tta_decoder_open(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_init_message(uint64_t, uint64_t);
bool ff_vive_tta_stream_info(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tta_sample_format(uint64_t, uint64_t);
bool ff_vive_tta_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tta_install(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tta_close_buffers(uint64_t, uint64_t *);
bool vive_tta_receive(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tta_decode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tta_words(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_channels(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_transfer(uint64_t);
bool ff_vive_tta_release(uint64_t);
bool ff_vive_tta_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_fill(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tta_publish(uint64_t, uint64_t);
bool ff_vive_tta_discard(uint64_t);
#endif
