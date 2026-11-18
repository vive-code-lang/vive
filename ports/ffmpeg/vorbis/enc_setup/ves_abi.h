/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VORBIS_ENCODER_SETUP_ABI_H
#define VIVE_VORBIS_ENCODER_SETUP_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_ves_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ves_class(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_close_queues(uint64_t);
bool ff_ves_count_books(uint64_t, uint64_t *);
bool ff_ves_dsp(uint64_t, uint64_t *);
bool ff_ves_floor(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_headers(uint64_t, uint64_t, uint64_t *);
bool ff_ves_init_book(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ves_limits(uint64_t, uint64_t, uint64_t);
bool ff_ves_mapping(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_mode(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_release(uint64_t);
bool ff_ves_release_book(uint64_t, uint64_t);
bool ff_ves_residue(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_sort(uint64_t, uint64_t *);
bool ff_ves_start(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_ves_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ves_uninit_transform(uint64_t, uint64_t);
bool ff_ves_workspace(uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ves_close(uint64_t x0);
bool vive_ves_floor_books(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_ves_floor_rows(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_ves_headers(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t *result);
bool vive_ves_lengths(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);
bool vive_ves_limits(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_ves_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_ves_residue_books(uint8_t *p0, size_t n0);
bool vive_ves_vectors(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8);
#endif
#endif
