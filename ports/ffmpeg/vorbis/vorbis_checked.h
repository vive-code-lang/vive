/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VORBIS_CHECKED_H
#define VIVE_FFMPEG_VORBIS_CHECKED_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#define VORBIS_READ(p, count)  (const uint8_t *)(p), ((size_t)(count) * sizeof(*(p)))
#define VORBIS_WRITE(p, count) (uint8_t *)(p), ((size_t)(count) * sizeof(*(p)))

bool vbe_book(uint64_t, uint64_t, uint64_t *);
bool vbe_capacity(uint64_t, uint64_t *);
bool vbe_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vbe_dimensions(uint64_t, uint64_t, uint64_t *);
bool vbe_floor_class(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vbe_put(uint64_t, uint64_t, uint64_t);
bool vbe_subclass(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbe_subtract(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vbe_symbol(uint64_t, uint64_t, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vorbis_accumulate(uint8_t *coeffs, size_t coeffs_bytes, const uint8_t *code, size_t code_bytes,
                            uint64_t kind, uint64_t channel, uint64_t channels, uint64_t samples, uint64_t offset,
                            uint64_t vector, uint64_t step, uint64_t dimensions, uint64_t big);
bool vive_vorbis_codewords(const uint8_t *lengths, size_t lengths_bytes, uint8_t *codes, size_t codes_bytes,
                           uint8_t *exits, size_t exits_bytes, uint64_t big, uint64_t *result);
bool vive_vorbis_collect(const uint8_t *coeffs, size_t coeffs_bytes, uint8_t *vec, size_t vec_bytes,
                         uint64_t start, uint64_t dimensions, uint64_t samples, uint64_t channels, uint64_t big);
bool vive_vorbis_couple(uint8_t *magnitude, size_t magnitude_bytes, uint8_t *angle, size_t angle_bytes,
                        uint64_t count, uint64_t inverse, uint64_t big);
bool vive_vorbis_floor_bits(uint64_t encoder, uint64_t floor, uint64_t writer, const uint8_t *levels,
                            size_t levels_bytes, const uint8_t *coded, size_t coded_bytes, uint64_t partitions,
                            uint64_t range, uint64_t big, uint64_t *result);
bool vive_vorbis_floor_fit(const uint8_t *coeffs, size_t coeffs_bytes, const uint8_t *posts, size_t posts_bytes,
                           const uint8_t *db, size_t db_bytes, uint8_t *averages, size_t averages_bytes,
                           uint8_t *levels, size_t levels_bytes, uint64_t count, uint64_t quality,
                           uint64_t multiplier, uint64_t big);
bool vive_vorbis_floor_neighbors(uint8_t *posts, size_t posts_bytes, uint64_t count, uint64_t big,
                                 uint64_t *result);
bool vive_vorbis_floor_pack(const uint8_t *posts, size_t posts_bytes, const uint8_t *levels, size_t levels_bytes,
                            uint8_t *flags, size_t flags_bytes, uint64_t count, uint64_t range, uint64_t big);
bool vive_vorbis_floor_render(const uint8_t *posts, size_t posts_bytes, const uint8_t *levels,
                              size_t levels_bytes, const uint8_t *flags, size_t flags_bytes, const uint8_t *db,
                              size_t db_bytes, uint8_t *out, size_t out_bytes, uint64_t count,
                              uint64_t multiplier, uint64_t samples, uint64_t big);
bool vive_vorbis_nearest(const uint8_t *lens, size_t lens_bytes, const uint8_t *powers, size_t powers_bytes,
                         const uint8_t *vectors, size_t vectors_bytes, const uint8_t *input, size_t input_bytes,
                         uint64_t dimensions, uint64_t big, uint64_t *result);
bool vive_vorbis_normalize(uint8_t *coeffs, size_t coeffs_bytes, const uint8_t *floor, size_t floor_bytes,
                           uint64_t count, uint64_t big);
bool vive_vorbis_nth_root(uint64_t entries, uint64_t dimensions, uint64_t *result);
bool vive_vorbis_residue_bits(uint64_t encoder, uint64_t writer, const uint8_t *classes, size_t classes_bytes,
                              const uint8_t *books, size_t books_bytes, uint64_t coeffs, uint64_t begin,
                              uint64_t partitions, uint64_t size, uint64_t classifications, uint64_t classbook,
                              uint64_t samples, uint64_t channels, uint64_t *result);
bool vive_vorbis_residue_classes(const uint8_t *coeffs, size_t coeffs_bytes, const uint8_t *maxima,
                                 size_t maxima_bytes, uint8_t *classes, size_t classes_bytes, uint64_t begin,
                                 uint64_t size, uint64_t count, uint64_t classifications, uint64_t samples,
                                 uint64_t big);
bool vive_vorbis_subtract(uint8_t *coeffs, size_t coeffs_bytes, const uint8_t *code, size_t code_bytes,
                          uint64_t start, uint64_t dimensions, uint64_t samples, uint64_t channels, uint64_t big);
bool vive_vp_ident(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp_modes(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                   uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp_duration(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
