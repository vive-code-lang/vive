/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CAVLC_INTRA_H
#define VIVE_FFMPEG_CAVLC_INTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_avcl_intra_bits(uint64_t job, uint64_t pos);
bool ff_vive_avcl_intra_trace(uint64_t job, uint64_t left, uint64_t top, uint64_t minimum);
bool ff_vive_avcl_intra_report(uint64_t job, uint64_t small, uint64_t fault);
bool ff_vive_avcl_intra_luma16(uint64_t job, uint64_t mode, uint64_t valid);
bool ff_vive_avcl_intra_chroma(uint64_t job, uint64_t mode);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cavlc_intra(const uint8_t *src, size_t bytes, uint8_t *cache, size_t cache_size,
                          uint8_t *history, size_t history_size, uint64_t job, uint64_t start,
                          uint64_t cap, uint64_t kind, uint64_t allowed, uint64_t chroma,
                          uint64_t top, uint64_t left, uint64_t mode16, uint64_t trace,
                          uint64_t *out_kind, uint64_t *refused);
#endif
#endif
