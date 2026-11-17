/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TTA_ENCODE_EXPORTS_H
#define TTA_ENCODE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tta_encoder_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_enc_precision(uint64_t);
bool ff_vive_tta_enc_configure(uint64_t, uint64_t, uint64_t);

bool vive_tta_encoder_close(uint64_t, uint64_t *);
bool vive_tta_pack(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tta_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_enc_channels(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_enc_save(uint64_t);
bool ff_vive_tta_enc_free(uint64_t);
bool ff_vive_tta_enc_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tta_enc_fill(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tta_enc_publish(uint64_t, uint64_t);
bool ff_vive_tta_enc_discard(uint64_t);
#endif
