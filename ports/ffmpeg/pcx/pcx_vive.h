/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCX_H
#define VIVE_PCX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_pcx_read_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_pcx_pack_line(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_pcx_decode_rows(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *);
bool vive_pcx_begin_image(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_pcx_finish_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_PCX_DECODER_HOST)
static inline bool ff_vive_pcx_get_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_pcx_project_frame(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_vive_pcx_frame_rows(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                         uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_vive_pcx_frame_palette(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_vive_pcx_publish_frame(uint64_t);
static inline bool ff_vive_pcx_discard_frame(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_PCX_ENCODER_HOST)
static inline bool ff_vive_pcx_project_input(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_vive_pcx_get_packet(uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_pcx_packet_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_vive_pcx_pack_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_pcx_packet_palette(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_pcx_publish_packet(uint64_t, uint64_t);
static inline bool ff_vive_pcx_discard_packet(uint64_t);
#endif
