/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_BLOCK_READER_H
#define VIVE_MKV_BLOCK_READER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_block_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *);
bool vive_mkv_block_lace_duration(uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_mkv_b_number(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_select(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_b_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_index(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_b_seek(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_clear_skip(uint64_t);
bool ff_vive_mkv_b_laces(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_durations(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_end(uint64_t, uint64_t);
bool ff_vive_mkv_b_frame_kind(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_b_lace_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_b_decode(uint64_t, uint64_t *);
bool ff_vive_mkv_b_detach(uint64_t);
bool ff_vive_mkv_b_real(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_b_text(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_b_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_b_free(uint64_t);
bool ff_vive_mkv_b_advance(uint64_t, uint64_t);
#endif
