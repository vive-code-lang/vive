/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DNXHD_BLOCKS_H
#define VIVE_FFMPEG_DNXHD_BLOCKS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdnb_pad(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdnb_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdnb_clear(uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_dnxhd_component(uint64_t block, uint64_t full_chroma, uint64_t *plane);
bool vive_dnxhd_mirror(const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t origin, uint64_t pitch, uint64_t wide, uint64_t big);
bool vive_dnxhd_load_blocks(uint64_t ctx, uint64_t mb_x, uint64_t mb_y, uint64_t width, uint64_t height,
                            uint64_t mb_rows, uint64_t wide, uint64_t full_chroma, uint64_t fields,
                            uint64_t pad_edges, uint64_t y_pitch, uint64_t uv_pitch,
                            uint64_t y_bottom, uint64_t uv_bottom);
#endif
#endif
