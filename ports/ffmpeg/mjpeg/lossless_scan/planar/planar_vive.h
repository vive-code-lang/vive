/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LJPEG_PLANAR_H
#define VIVE_LJPEG_PLANAR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ljp_planar_restart(uint64_t job, uint64_t *restart, uint64_t *available);
bool ff_vive_ljp_planar_bind(uint64_t job, uint64_t component, uint64_t mx, uint64_t my,
                             uint64_t top, uint64_t left, uint64_t storage, uint64_t shift,
                             uint64_t mask);
bool ff_vive_ljp_planar_residual(uint64_t job, uint64_t table, uint64_t *error);
bool ff_vive_ljp_planar_eof(uint64_t job);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jpeg_lossless_planar_scan(uint64_t job, uint64_t columns, uint64_t rows,
                                    uint64_t components, uint64_t precision, uint64_t point);
bool vive_jpeg_lossless_planar_component(uint8_t *plane, size_t extent, uint64_t job,
                                         uint64_t origin, uint64_t pitch, uint64_t width,
                                         uint64_t height, uint64_t h, uint64_t v, uint64_t blocks,
                                         uint64_t table, uint64_t mx, uint64_t my, uint64_t top,
                                         uint64_t left, uint64_t storage, uint64_t shift,
                                         uint64_t mask, uint64_t mode, uint64_t big, uint64_t bottom);
#endif
#endif
