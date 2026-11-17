/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_CONTEXT_API_H
#define VIVE_AV1_CONTEXT_API_H
#include <stdint.h>
#include <stdbool.h>
bool vive_av1_select_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_sequence_context(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_current_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1c_bad_profile(uint64_t job);
bool ff_vive_av1c_offer(uint64_t job, uint64_t device, uint64_t *cached);
bool ff_vive_av1c_reuse(uint64_t job, uint64_t pixel);
bool ff_vive_av1c_choose(uint64_t job, uint64_t pixel, uint64_t *choice, uint64_t *accelerated);
bool ff_vive_av1c_no_device(uint64_t job);
bool ff_vive_av1c_save_format(uint64_t job, uint64_t pixel, uint64_t choice);
bool ff_vive_av1c_color(uint64_t job);
bool ff_vive_av1c_chroma(uint64_t job, uint64_t location);
bool ff_vive_av1c_grain(uint64_t job, uint64_t flag);
bool ff_vive_av1c_dimension(uint64_t codec, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vive_av1c_clock(uint64_t job, uint64_t *ticks, uint64_t *units, uint64_t *scale);
bool ff_vive_av1c_rate(uint64_t job, uint64_t num, uint64_t den);
bool ff_vive_av1c_pixel(uint64_t job);
bool ff_vive_av1c_bind(uint64_t codec);
bool ff_vive_av1c_grow(uint64_t codec, uint64_t count, uint64_t *status);
bool ff_vive_av1c_tiles(uint64_t codec, uint64_t count);
bool ff_vive_av1c_negotiate(uint64_t codec, uint64_t *status);
bool ff_vive_av1c_has_params(uint64_t codec, uint64_t *present);
bool ff_vive_av1c_params(uint64_t codec, uint64_t *status);
bool ff_vive_av1c_frame_size(uint64_t codec, uint64_t *current_w, uint64_t *current_h);
bool ff_vive_av1c_sar(uint64_t codec, uint64_t sar_num, uint64_t sar_den, uint64_t *status);
bool ff_vive_av1c_buffer(uint64_t codec, uint64_t *status);
bool ff_vive_av1c_kind(uint64_t codec, uint64_t key, uint64_t picture);
bool ff_vive_av1c_private(uint64_t codec, uint64_t *status);
bool ff_vive_av1c_unref(uint64_t codec);
bool ff_vive_av1c_properties(uint64_t codec);
bool ff_vive_av1c_error(uint64_t codec, uint64_t reason);
#endif
