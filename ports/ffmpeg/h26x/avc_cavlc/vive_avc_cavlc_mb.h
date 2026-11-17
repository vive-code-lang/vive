/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CAVLC_MB_H
#define VIVE_AVC_CAVLC_MB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cavlc_pcm_bits(uint64_t chroma, uint64_t depth, uint64_t *bits);
bool vive_avc_cavlc_decode(const uint8_t *src, size_t bytes, uint64_t job,
                          uint64_t start, uint64_t end, uint64_t cap, uint64_t invalid,
                          uint64_t x, uint64_t y, uint64_t stride, uint64_t total,
                          uint64_t picture, uint64_t slice, uint64_t mbaff,
                          uint64_t skip, uint64_t field, uint64_t chroma, uint64_t depth,
                          uint64_t dct, uint64_t *result);
#endif

bool ff_vive_cavlc_mb_position(uint64_t job, uint64_t address);
bool ff_vive_cavlc_mb_skip_counter(uint64_t job, uint64_t run);
bool ff_vive_cavlc_mb_field(uint64_t job, uint64_t field);
bool ff_vive_cavlc_mb_skipped(uint64_t job, uint64_t pos);
bool ff_vive_cavlc_mb_clear_skip(uint64_t job);
bool ff_vive_cavlc_mb_mode(uint64_t job, uint64_t mode);
bool ff_vive_cavlc_mb_mark_slice(uint64_t job);
bool ff_vive_cavlc_mb_pcm_start(uint64_t job, uint64_t pos);
bool ff_vive_cavlc_mb_pcm_done(uint64_t job, uint64_t flags);
bool ff_vive_cavlc_mb_neighbors(uint64_t job, uint64_t flags);
bool ff_vive_cavlc_mb_caches(uint64_t job, uint64_t flags);
bool ff_vive_cavlc_mb_invalid_skip(uint64_t job, uint64_t run);
bool ff_vive_cavlc_mb_invalid_type(uint64_t job, uint64_t code);
bool ff_vive_cavlc_mb_missing_pcm(uint64_t job);
bool ff_vive_cavlc_mb_cursor(uint64_t job, uint64_t pos);
bool ff_vive_cavlc_mb_intra(uint64_t job, uint64_t flags, uint64_t dct,
                            uint64_t *status, uint64_t *updated);
bool ff_vive_cavlc_mb_inter(uint64_t job, uint64_t parts, uint64_t flags,
                            uint64_t dct, uint64_t *status, uint64_t *updated, uint64_t *allowed);
bool ff_vive_cavlc_mb_motion(uint64_t job, uint64_t flags);
bool ff_vive_cavlc_mb_residual(uint64_t job, uint64_t flags, uint64_t pattern,
                               uint64_t dct, uint64_t *status);
#endif
