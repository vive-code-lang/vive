/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_WRITER_H
#define VIVE_FFMPEG_MJPEG_WRITER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_jpeg_writer_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_jpeg_writer_flush(uint64_t);
bool ff_vive_jpeg_writer_bytes(uint64_t, const uint8_t *, size_t);
bool ff_vive_jpeg_writer_chunk(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_jpeg_writer_reduced(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jpeg_writer_matrices_differ(uint64_t, uint64_t *);
bool ff_vive_jpeg_writer_quantized(uint64_t, uint64_t);
bool ff_vive_jpeg_writer_huffman(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_jpeg_writer_reserve_length(uint64_t, uint64_t *);
bool ff_vive_jpeg_writer_seal_length(uint64_t, uint64_t, uint64_t);

bool vive_jpeg_amplitude_bits(uint64_t, uint64_t *, uint64_t *);
bool vive_mjpeg_writer_count(const uint8_t *, size_t, uint64_t *);
bool vive_mjpeg_writer_extent(const uint8_t *, size_t, uint64_t *);
bool vive_mjpeg_writer_codes(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t);
bool vive_mjpeg_writer_quant(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_mjpeg_writer_capacity(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mjpeg_writer_icc_chunk(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mjpeg_writer_padding(uint64_t, uint64_t *, uint64_t *);
bool vive_mjpeg_writer_escape(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mjpeg_writer_sampling(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t *, uint64_t *, uint64_t *);
bool vive_mjpeg_writer_range_allowed(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpeg_writer_wire_table(uint64_t, uint64_t, const uint8_t *, size_t,
                                  const uint8_t *, size_t, uint64_t *);
bool vive_mjpeg_writer_field(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mjpeg_writer_octets(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_put_bits_finish(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpeg_writer_header(uint64_t job, const uint8_t *ident, size_t ident_len,
                             const uint8_t *limited, size_t limited_len, const uint8_t *icc, size_t icc_len,
                             uint64_t width, uint64_t height, uint64_t amv, uint64_t lossless,
                             uint64_t packed, uint64_t alpha, uint64_t first, uint64_t chroma,
                             uint64_t pred, uint64_t slices, uint64_t duplicated, uint64_t optimal,
                             uint64_t valid_sar, uint64_t num, uint64_t den, uint64_t bitexact,
                             uint64_t plain_yuv, uint64_t range);
bool vive_mjpeg_writer_trailer(uint64_t);
#endif
