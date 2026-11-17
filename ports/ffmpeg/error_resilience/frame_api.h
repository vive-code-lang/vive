/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ER_FRAME_API_H
#define VIVE_ER_FRAME_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vef_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vef_attach(uint64_t, uint64_t, uint64_t);
bool vef_average(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vef_await(uint64_t, uint64_t);
bool vef_block(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vef_chroma(uint64_t, uint64_t *);
bool vef_classify(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_clear(uint64_t, uint64_t);
bool vef_damage(uint64_t, uint64_t);
bool vef_decode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_filter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_guess_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_guess_mv(uint64_t);
bool vef_intra(uint64_t, uint64_t *);
bool vef_log(uint64_t, uint64_t, uint64_t);
bool vef_missing(uint64_t, uint64_t *);
bool vef_motion(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vef_mv(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_paint(uint64_t, uint64_t, uint64_t);
bool vef_picture(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vef_propagate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vef_release(uint64_t, uint64_t);
bool vef_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_retire(uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_set_dc(uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vef_smooth_dc(uint64_t, uint64_t, uint64_t, uint64_t);
bool vef_status(uint64_t, uint64_t, uint64_t *);
bool vef_temporal(uint64_t, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_er_dc_average(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_er_frame_end(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
