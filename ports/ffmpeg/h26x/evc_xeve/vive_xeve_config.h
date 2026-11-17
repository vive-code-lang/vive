/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_XEVE_CONFIG_H
#define VIVE_FFMPEG_XEVE_CONFIG_H
#include <stdbool.h>
#include <stdint.h>

bool vive_evc_xeve_init(uint64_t job, uint64_t *result);
bool ff_vive_xeve_cfg_limits(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_defaults(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_video(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_set_video(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xeve_cfg_rates(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_set_rate_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xeve_cfg_set_qp(uint64_t, uint64_t);
bool ff_vive_xeve_cfg_set_bitrate(uint64_t, uint64_t);
bool ff_vive_xeve_cfg_set_crf(uint64_t, uint64_t);
bool ff_vive_xeve_cfg_threads(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_cpu_count(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_pixel(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_space(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_set_codec(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xeve_cfg_preset(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_check(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_next_option(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_parse_option(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_create(uint64_t, uint64_t *);
bool ff_vive_xeve_cfg_feature(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_shifts(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xeve_cfg_image(uint64_t, uint64_t, uint64_t);
bool ff_vive_xeve_cfg_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xeve_cfg_encoding(uint64_t);
bool ff_vive_xeve_cfg_note(uint64_t, uint64_t);
#endif
