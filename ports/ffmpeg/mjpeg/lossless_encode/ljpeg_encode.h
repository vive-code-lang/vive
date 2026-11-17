/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LJPEG_ENCODE_H
#define VIVE_LJPEG_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ljpeg_check_format(uint64_t job, uint64_t *status);
bool ff_vive_ljpeg_history(uint64_t job, uint64_t records);
bool ff_vive_ljpeg_tables(uint64_t job);
bool ff_vive_ljpeg_icc(uint64_t job, uint64_t planned, uint64_t *capacity, uint64_t *status);
bool ff_vive_ljpeg_open_packet(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_ljpeg_header(uint64_t job, uint64_t *bits);
bool ff_vive_ljpeg_packed(uint64_t job, uint64_t width, uint64_t height,
                          uint64_t step, uint64_t components, uint64_t *status);
bool ff_vive_ljpeg_planar(uint64_t job, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vive_ljpeg_full(uint64_t job);
bool ff_vive_ljpeg_seal(uint64_t job, uint64_t header_bits);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ff_put_bits_finish(uint8_t *, size_t, uint64_t unit, uint64_t cache,
                            uint64_t free_bits, uint64_t *written);
bool vive_ljpeg_enc_capacity(uint64_t w, uint64_t h, uint64_t packed_components,
                             uint64_t horizontal, uint64_t vertical, uint64_t base, uint64_t *size);
bool vive_ljpeg_enc_open(uint64_t job, uint64_t width, uint64_t *status);
bool vive_ljpeg_enc_frame(uint64_t job, uint64_t width, uint64_t height,
                          uint64_t frame_width, uint64_t frame_height, uint64_t step,
                          uint64_t components, uint64_t horizontal, uint64_t vertical,
                          uint64_t base, uint64_t *status);
bool vive_ljpeg_enc_packed(const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                          uint64_t step, uint64_t components, uint64_t predictor, uint64_t unit,
                          uint64_t big, uint64_t cache, uint64_t free_bits,
                          uint64_t *used, uint64_t *pending, uint64_t *space,
                          uint64_t *missing, uint64_t *status);
bool vive_ljpeg_enc_planar(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t width, uint64_t height, uint64_t hsample, uint64_t vsample,
                          uint64_t y_at, uint64_t y_pitch, uint64_t cb_at, uint64_t cb_pitch,
                          uint64_t cr_at, uint64_t cr_pitch, uint64_t predictor, uint64_t unit,
                          uint64_t big, uint64_t cache, uint64_t free_bits,
                          uint64_t *used, uint64_t *pending, uint64_t *space,
                          uint64_t *missing, uint64_t *status);
#endif
#endif
