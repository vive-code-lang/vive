/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TARGA_VIVE_H
#define TARGA_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tga_dimensions(uint64_t, uint64_t);
bool vive_tga_read_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tga_start_image(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tga_finish_image(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_tga_unpack_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_tga_pack_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_tga_copy_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_tga_y216_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_TGA_DECODER_HOST)
static inline bool ff_tga_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool tga_get_frame(uint64_t, uint64_t *);
static inline bool tga_output_plane(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_frame_palette(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_raw_rows(uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_frame_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static inline bool tga_writable(uint64_t, uint64_t, uint64_t *);
static inline bool tga_publish_frame(uint64_t);
static inline bool tga_discard_frame(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_TGA_ENCODER_HOST)
static inline bool ff_tga_input(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_get_packet(uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_packet_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_packet_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_packet_footer(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_publish_packet(uint64_t, uint64_t);
static inline bool ff_tga_discard_packet(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_TGA_CINEWAVE_HOST)
static inline bool tga_get_frame(uint64_t, uint64_t *);
static inline bool tga_output_plane(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_y216_line(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool tga_writable(uint64_t, uint64_t, uint64_t *);
static inline bool tga_publish_frame(uint64_t);
static inline bool tga_discard_frame(uint64_t);
#endif
#endif
