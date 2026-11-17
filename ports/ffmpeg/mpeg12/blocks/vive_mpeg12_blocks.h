/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPEG12_BLOCKS_H
#define VIVE_FFMPEG_MPEG12_BLOCKS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define VIVE_MPV_INPUT const uint8_t *, size_t
bool vive_mpeg12_decode_block(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT,
                              VIVE_MPV_INPUT, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define VIVE_MPV_EDIT uint8_t *, size_t
bool vive_mpeg12_decode_mb(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT,
                           VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_EDIT, VIVE_MPV_EDIT,
                           VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT,
                           uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mpeg12_decode_texture(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT,
                                VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_EDIT,
                                VIVE_MPV_EDIT, VIVE_MPV_EDIT, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#define VIVE_MPV_WORD uint64_t
#define VIVE_MPV_OUT uint64_t *
bool vive_mpeg12_slice_open(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD,
                            VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_export_motion(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_WORD,
                               VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD);
bool vive_mpeg12_slice_reset(VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_WORD,
                             VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_slice_increment(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD,
                                 VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_slice_row(VIVE_MPV_INPUT, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD,
                           VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD,
                           VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_WORD, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_fit(uint64_t, uint64_t, uint64_t, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_start(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_EDIT, VIVE_MPV_EDIT,
                           uint64_t, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_mb(VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, VIVE_MPV_INPUT,
                        VIVE_MPV_INPUT, VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_EDIT,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_plane(uint64_t, uint64_t, uint64_t, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_end(uint64_t, uint64_t, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_default_matrix(VIVE_MPV_EDIT, VIVE_MPV_EDIT, VIVE_MPV_INPUT, VIVE_MPV_INPUT, uint64_t);
bool vive_mpeg12_ipu_header(VIVE_MPV_INPUT, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
bool vive_mpeg12_ipu_marker(VIVE_MPV_INPUT, uint64_t, VIVE_MPV_OUT, VIVE_MPV_OUT, VIVE_MPV_OUT);
#undef VIVE_MPV_WORD
#undef VIVE_MPV_OUT
#undef VIVE_MPV_EDIT
bool vive_mpeg12_rl_cells(uint8_t *, size_t, VIVE_MPV_INPUT, VIVE_MPV_INPUT,
                          uint64_t, uint64_t, uint64_t);
#undef VIVE_MPV_INPUT
#endif
#endif
