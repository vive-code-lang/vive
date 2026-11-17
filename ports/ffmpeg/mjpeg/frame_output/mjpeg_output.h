/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_OUTPUT_H
#define VIVE_FFMPEG_MJPEG_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_out_chroma(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_out_hrow(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_out_vplane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_out_flip(uint64_t, uint64_t, uint64_t);
bool ff_vive_out_swap(uint64_t, uint64_t, uint64_t);
bool ff_vive_out_inks(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_out_stereo(uint64_t);
bool ff_vive_out_icc_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_out_icc_alloc(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_out_icc_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_out_exif(uint64_t);
bool ff_vive_out_crop(uint64_t, uint64_t, uint64_t);

bool vive_mjpeg_output_horizontal(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_output_vertical(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_output_color_row(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mjpeg_output_frame(uint64_t job, uint64_t width, uint64_t height, uint64_t pic_width,
                             uint64_t pic_height, uint64_t frame_height, uint64_t components,
                             uint64_t wide, uint64_t horizontal, uint64_t vertical,
                             uint64_t flipped, uint64_t rgb, uint64_t format, uint64_t adobe,
                             uint64_t has_stereo, uint64_t iccnum, uint64_t iccread,
                             uint64_t has_exif, uint64_t crop_tag, uint64_t coded,
                             uint64_t orig, uint64_t display, uint64_t lowres, uint64_t *result);
#endif
