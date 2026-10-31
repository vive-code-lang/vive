/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_DECODER_OUTCOME_H
#define VIVE_WV_DECODER_OUTCOME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_wv_require_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_reset_buffers(uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_wv_decode_status(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_reset_fields(uint64_t, uint64_t);
bool ff_vive_wv_decode_log(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
