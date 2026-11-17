/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_OUTPUT_API_H
#define VIVE_AV1_OUTPUT_API_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool vive_av1_t35(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_av1_output_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_grain_plane(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool ff_vive_av1o_captions(uint64_t job, uint64_t pos, uint64_t *status);
bool ff_vive_av1o_attach_captions(uint64_t job, uint64_t *status);
bool ff_vive_av1o_caption_mark(uint64_t job);
bool ff_vive_av1o_hdrplus(uint64_t job, uint64_t pos, uint64_t *status);
bool ff_vive_av1o_dovi(uint64_t job, uint64_t pos, uint64_t *status);
bool ff_vive_av1o_dovi_warning(uint64_t job);
bool ff_vive_av1o_attach_dovi(uint64_t job, uint64_t *status);
bool ff_vive_av1o_ref(uint64_t job, uint64_t *status);
bool ff_vive_av1o_unref(uint64_t job);
bool ff_vive_av1o_master_new(uint64_t job, uint64_t *status, uint64_t *present);
bool ff_vive_av1o_master_primary(uint64_t job, uint64_t i, uint64_t den);
bool ff_vive_av1o_master_white(uint64_t job, uint64_t den);
bool ff_vive_av1o_master_luma(uint64_t job, uint64_t max_den, uint64_t min_den);
bool ff_vive_av1o_light(uint64_t job, uint64_t *status);
bool ff_vive_av1o_pop(uint64_t job, uint64_t *status);
bool ff_vive_av1o_t35(uint64_t job, uint64_t *status);
bool ff_vive_av1o_release(uint64_t job);
bool ff_vive_av1o_grain_fields(uint64_t job, uint64_t *bias, uint64_t *shift);
bool ff_vive_av1o_grain_new(uint64_t job, uint64_t scaling, uint64_t coeff_shift, uint64_t *status);
bool ff_vive_av1o_grain_plane(uint64_t job, uint64_t plane);
bool ff_vive_av1o_times(uint64_t job);
#endif
