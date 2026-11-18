/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SEEK_BINARY_ABI_H
#define VIVE_FFMPEG_SEEK_BINARY_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_seek_binary_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_binary_last(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_seek_binary_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

bool ff_vive_sb_stamp(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sb_wrap(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sb_size(uint64_t, uint64_t *);
bool ff_vive_sb_data(uint64_t, uint64_t *);
bool ff_vive_sb_open(uint64_t, uint64_t *);
bool ff_vive_sb_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sb_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sb_reader(uint64_t);
bool ff_vive_sb_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sb_flush(uint64_t);
bool ff_vive_sb_update(uint64_t, uint64_t);
bool ff_vive_sb_start(uint64_t, uint64_t, uint64_t);
bool ff_vive_sb_cached(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sb_unused_low(uint64_t);
bool ff_vive_sb_forward(uint64_t, uint64_t);
bool ff_vive_sb_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sb_observe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sb_missing(uint64_t);
#endif
