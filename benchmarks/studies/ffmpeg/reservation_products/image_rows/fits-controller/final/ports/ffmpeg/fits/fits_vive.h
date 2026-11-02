/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FITS_H
#define VIVE_FITS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_fits_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_fits_encode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_fits_zero_tail(uint8_t *, size_t, uint64_t);
bool vive_fits_card(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_fits_card_step(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_fits_output_format(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fits_probe_bytes(const uint8_t *, size_t);
bool vive_fits_hdu_extent(const uint64_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_fits_decode_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif /* VIVE_FITS_H */
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_FITS_MUX)
static inline bool ff_fits_mux_primary(uint64_t, uint64_t);
static inline bool ff_fits_mux_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_mux_header(uint64_t, uint64_t);
static inline bool ff_fits_mux_payload(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_FITS_CARD)
static inline bool ff_fits_field(uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_axis(uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_clear_axes(uint64_t);
static inline bool ff_fits_decimal(uint64_t, uint64_t *);
static inline bool ff_fits_le_f64(uint64_t, uint64_t, uint64_t *);
static inline bool ff_fits_warn_simple(uint64_t);
static inline bool ff_fits_metadata(uint64_t, uint64_t *);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_FITS_DEMUX)
static inline bool ff_fits_open_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_demux_primary(uint64_t, uint64_t);
static inline bool ff_fits_is_extension(uint64_t, uint64_t *);
static inline bool ff_fits_hdu_init(uint64_t, uint64_t);
static inline bool ff_fits_append(uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_fits_block_card(uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_fits_hdu(uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_fits_skip(uint64_t, uint64_t, uint64_t *);
static inline bool ff_fits_packet_size(uint64_t, uint64_t *);
static inline bool ff_fits_packet_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_packet_clear(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_FITS_DECODER)
static inline bool ff_fits_decode_init(uint64_t, uint64_t);
static inline bool ff_fits_warn_blank(uint64_t);
static inline bool ff_fits_decode_card(uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_fits_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_fits_controls(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_fits_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_fits_frame_acquire(uint64_t, uint64_t *);
static inline bool ff_fits_frame_planes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_fits_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_frame_publish(uint64_t);
static inline bool ff_fits_frame_discard(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_FITS_ENCODER)
static inline bool ff_fits_project(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_acquire(uint64_t, uint64_t, uint64_t *);
static inline bool ff_fits_validate(uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_pad(uint64_t, uint64_t, uint64_t);
static inline bool ff_fits_publish(uint64_t, uint64_t);
static inline bool ff_fits_discard(uint64_t);
#endif
