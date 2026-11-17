/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPEG12_DECODER_H
#define VIVE_FFMPEG_MPEG12_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define MPEG12_R const uint8_t *, size_t
#define MPEG12_W uint8_t *, size_t
#define MPEG12_OUT uint64_t *
bool vive_mpeg12_picture_fields(MPEG12_R, MPEG12_W, uint64_t, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_gop_fields(MPEG12_R, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_sequence_ext(MPEG12_R, MPEG12_W, uint64_t, uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_sequence_display(MPEG12_R, uint64_t, uint64_t, uint64_t, uint64_t,
                                  MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_display_positions(MPEG12_R, MPEG12_W, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT);
bool vive_mpeg12_picture_coding(MPEG12_R, MPEG12_W, MPEG12_W, MPEG12_R, MPEG12_R, MPEG12_R,
                                uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_default_matrices(MPEG12_W, MPEG12_W, MPEG12_W, MPEG12_W,
                                  MPEG12_R, MPEG12_R, MPEG12_R, uint64_t);
bool vive_mpeg12_quant_extension(MPEG12_R, MPEG12_W, MPEG12_W, MPEG12_W, MPEG12_W, MPEG12_R, MPEG12_R,
                                 uint64_t, uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_sequence_fields(MPEG12_R, MPEG12_W, MPEG12_W, MPEG12_W, MPEG12_W, MPEG12_W,
                                 MPEG12_R, MPEG12_R, MPEG12_R, MPEG12_R, uint64_t, uint64_t, uint64_t,
                                 MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_user_tags(MPEG12_R, uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_caption_plan(MPEG12_R, uint64_t, uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_caption_write(MPEG12_R, MPEG12_W, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mpeg12_chunk(MPEG12_R, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_slice_y(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT);
bool vive_mpeg12_slice_admit(MPEG12_W, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_field_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_sample_aspect(MPEG12_R, MPEG12_R, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_output_format(uint64_t, uint64_t, uint64_t, MPEG12_OUT);
bool vive_mpeg12_reconfigure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT);
bool vive_mpeg12_stream_timing(MPEG12_R, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               MPEG12_OUT, MPEG12_OUT, MPEG12_OUT, MPEG12_OUT);
bool vive_mpeg12_output_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT);
bool vive_mpeg12_packet_kind(MPEG12_R, uint64_t, uint64_t, uint64_t, uint64_t, MPEG12_OUT);
#undef MPEG12_OUT
#undef MPEG12_W
#undef MPEG12_R
#endif
#endif
