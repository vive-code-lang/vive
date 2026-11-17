/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ1_DECODER_H
#define VIVE_SVQ1_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_svq1_materialize(uint64_t job, uint64_t book, uint64_t width, uint64_t unit,
                              uint64_t first, uint64_t big, uint64_t *next);
bool ff_vive_svq1_motion_pixels(uint64_t job, uint64_t slot, uint64_t fx, uint64_t fy,
                                uint64_t dx, uint64_t dy, uint64_t sx, uint64_t sy);
bool ff_vive_svq1_reader(uint64_t token, uint64_t swapped, uint64_t *status);
bool ff_vive_svq1_code(uint64_t token, uint64_t *code);
bool ff_vive_svq1_rotation(uint64_t token, uint64_t size, uint64_t *ok);
bool ff_vive_svq1_temporal(uint64_t token, uint64_t reference, uint64_t buggy);
bool ff_vive_svq1_picture(uint64_t token, uint64_t kind, uint64_t nonref);
bool ff_vive_svq1_checksum(uint64_t token, uint64_t value);
bool ff_vive_svq1_message(uint64_t token, const uint8_t *text, size_t size);
bool ff_vive_svq1_geometry(uint64_t token, uint64_t width, uint64_t height);
bool ff_vive_svq1_frame_header(uint64_t token, uint64_t *fault, uint64_t *width, uint64_t *height,
                               uint64_t *kind, uint64_t *nonref, uint64_t *left);
bool ff_vive_svq1_dimensions(uint64_t token, uint64_t w, uint64_t h, uint64_t *status);
bool ff_vive_svq1_buffer(uint64_t token, uint64_t reference, uint64_t *status);
bool ff_vive_svq1_vectors(uint64_t token, uint64_t bytes, uint64_t *ok);
bool ff_vive_svq1_previous(uint64_t token, uint64_t plane, uint64_t w, uint64_t h, uint64_t *ok);
bool ff_vive_svq1_clear(uint64_t token, uint64_t count);
bool ff_vive_svq1_decode_block(uint64_t token, uint64_t kind, uint64_t plane, uint64_t x, uint64_t y,
                               uint64_t w, uint64_t h, uint64_t *status);
bool ff_vive_svq1_record(uint64_t token, uint64_t *status);
bool ff_vive_svq1_output(uint64_t token);
bool ff_vive_svq1_notice(uint64_t token, uint64_t code);
bool ff_vive_svq1_allocate_reference(uint64_t token, uint64_t *ok);
bool ff_vive_svq1_configure(uint64_t token, uint64_t width, uint64_t height, uint64_t temp);
bool ff_vive_svq1_dispose(uint64_t token, uint64_t owner);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq1_block(const uint8_t *packet, size_t packet_bytes, const uint8_t *cells,
                     size_t cells_bytes, const uint8_t *roots, size_t roots_bytes, const uint8_t *code0,
                     size_t code0_bytes, const uint8_t *code1, size_t code1_bytes, const uint8_t *code2,
                     size_t code2_bytes, const uint8_t *code3, size_t code3_bytes, uint8_t *state,
                     size_t state_bytes, uint8_t *pixels, size_t pixels_bytes, uint8_t *queue,
                     size_t queue_bytes, uint64_t first, uint64_t pitch, uint64_t inter, uint64_t buggy,
                     uint64_t big, uint64_t *invalid);
bool vive_svq1_book(const uint8_t *pairs, size_t pairs_bytes, uint8_t *order, size_t order_bytes,
                    uint8_t *twin, size_t twin_bytes, uint8_t *bins, size_t bins_bytes, uint8_t *stack,
                    size_t stack_bytes, uint8_t *cells, size_t cells_bytes, uint64_t unit,
                    uint64_t width, uint64_t first, uint64_t big, uint64_t *next);
bool vive_svq1_delta(uint64_t job, const uint8_t *packet, size_t packet_bytes, const uint8_t *cells,
                     size_t cells_bytes, const uint8_t *roots, size_t roots_bytes,
                     const uint8_t *previous, size_t previous_bytes, uint8_t *state, size_t state_bytes,
                     uint8_t *motion, size_t motion_bytes, uint8_t *temporary, size_t temporary_bytes,
                     uint8_t *pixels, size_t pixels_bytes, uint64_t src, uint64_t dst, uint64_t pitch,
                     uint64_t x, uint64_t y, uint64_t width, uint64_t height, uint64_t big,
                     uint64_t *invalid, uint64_t *residual);
bool vive_svq1_tables(uint64_t job, uint8_t *roots, size_t roots_bytes, uint64_t big);
bool vive_svq1_decode_end(uint64_t ctx, uint64_t flush);
bool vive_svq1_frame(uint64_t job, uint64_t size, uint64_t discard, uint64_t gray, uint64_t invalid,
                     uint64_t nomem, uint64_t *status);
bool vive_svq1_header(uint64_t job, const uint8_t *packet, size_t packet_bytes, const uint8_t *cipher,
                      size_t cipher_bytes, const uint8_t *sizes, size_t sizes_bytes, uint8_t *state,
                      size_t state_bytes, uint8_t *text, size_t text_bytes, uint64_t code,
                      uint64_t previous, uint64_t extra, uint64_t width, uint64_t height, uint64_t big,
                      uint64_t *fault);
bool vive_svq1_prefix(const uint8_t *src, size_t src_bytes, uint8_t *state, size_t state_bytes,
                      uint64_t skip, uint64_t *code);
bool vive_svq1_rotate(const uint8_t *src, size_t src_bytes, uint8_t *swapped, size_t swapped_bytes,
                      uint64_t big);
bool vive_svq1_decode_start(uint64_t ctx, uint64_t width, uint64_t height, uint64_t nomem, uint64_t *status);
#endif
#endif
