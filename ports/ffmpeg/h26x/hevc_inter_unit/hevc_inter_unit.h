/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_INTER_UNIT_H
#define VIVE_HEVC_INTER_UNIT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_inter_unit_merge_flag(uint64_t job, uint64_t *selected);
bool ff_vive_inter_unit_merge_index(uint64_t job, uint64_t *index);
bool ff_vive_inter_unit_merge(uint64_t job, uint64_t index);
bool ff_vive_inter_unit_neighbours(uint64_t job);
bool ff_vive_inter_unit_direction(uint64_t job, uint64_t *direction);
bool ff_vive_inter_unit_reference_index(uint64_t job, uint64_t count, uint64_t *index);
bool ff_vive_inter_unit_difference(uint64_t job, uint64_t list, uint64_t *x, uint64_t *y);
bool ff_vive_inter_unit_zero_difference(uint64_t job);
bool ff_vive_inter_unit_predictor(uint64_t job, uint64_t *flag);
bool ff_vive_inter_unit_vector(uint64_t job, uint64_t list, uint64_t index, uint64_t flags,
                          uint64_t mvp, uint64_t *x, uint64_t *y);
bool ff_vive_inter_unit_put_vector(uint64_t job, uint64_t list, uint64_t x, uint64_t y);
bool ff_vive_inter_unit_publish(uint64_t job, uint64_t *flags, uint64_t *y0, uint64_t *y1);
bool ff_vive_inter_unit_bind(uint64_t job, uint64_t list, uint64_t *available);
bool ff_vive_inter_unit_wait(uint64_t job, uint64_t list, uint64_t row);
bool ff_vive_inter_unit_luma_uni(uint64_t job, uint64_t list, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_inter_unit_chroma_uni(uint64_t job, uint64_t list, uint64_t plane, uint64_t x, uint64_t y,
                              uint64_t w, uint64_t h);
bool ff_vive_inter_unit_luma_bi(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_inter_unit_chroma_bi(uint64_t job, uint64_t plane, uint64_t x, uint64_t y, uint64_t w, uint64_t h);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_inter_grid(const uint8_t *, size_t, uint8_t *, size_t, uint64_t x,
                          uint64_t y, uint64_t w, uint64_t h, uint64_t log_pu, uint64_t pitch);
bool vive_hevc_inter_unit(uint64_t job, const uint8_t *skip, size_t length, uint64_t x,
                          uint64_t y, uint64_t w, uint64_t h, uint64_t log_cb, uint64_t cb_pitch,
                          uint64_t max_merge, uint64_t bipred, uint64_t refs0, uint64_t refs1,
                          uint64_t zero_l1, uint64_t threaded, uint64_t format, uint64_t hs, uint64_t vs);
#endif
#endif
