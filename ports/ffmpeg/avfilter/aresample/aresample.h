/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ARESAMPLE_H
#define VIVE_FFMPEG_ARESAMPLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ars_open(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t no_pts, uint64_t oom,
                   uint64_t *code);
bool vive_ars_close(uint64_t ctx);
bool vive_ars_formats(uint64_t ctx, uint64_t job, uint64_t requested, uint64_t none, uint64_t *code);
bool vive_ars_config(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t in_rate, uint64_t out_rate,
                     uint64_t ltrt, uint64_t dpl2, uint64_t none, uint64_t dolby, uint64_t surround_ii,
                     uint64_t *code);
bool vive_ars_activate(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t rate, uint64_t out_rate,
                       uint64_t num, uint64_t den, uint64_t no_pts, uint64_t oom, uint64_t not_ready,
                       uint64_t *code);

bool vars_ack(uint64_t, uint64_t *, uint64_t *);
bool vars_alloc(uint64_t);
bool vars_buffer(uint64_t, uint64_t, uint64_t *);
bool vars_clean_layout(uint64_t);
bool vars_connect(uint64_t, uint64_t *);
bool vars_consume(uint64_t, uint64_t *, uint64_t *);
bool vars_convert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vars_delay(uint64_t, uint64_t, uint64_t *);
bool vars_different(uint64_t, uint64_t, uint64_t *);
bool vars_dispose(uint64_t);
bool vars_downmix(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vars_downstream(uint64_t, uint64_t *);
bool vars_finish(uint64_t, uint64_t, uint64_t);
bool vars_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vars_info(uint64_t, uint64_t *, uint64_t *);
bool vars_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vars_layout_option(uint64_t, uint64_t *);
bool vars_mix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vars_next_pts(uint64_t, uint64_t, uint64_t *);
bool vars_options(uint64_t, uint64_t *, uint64_t *);
bool vars_output_layout(uint64_t, uint64_t, uint64_t *);
bool vars_properties(uint64_t, uint64_t);
bool vars_publish_config(uint64_t);
bool vars_rate(uint64_t, uint64_t);
bool vars_release(uint64_t);
bool vars_remove_link_downmix(uint64_t);
bool vars_request(uint64_t);
bool vars_resize(uint64_t, uint64_t, uint64_t);
bool vars_set_pts(uint64_t, uint64_t);
bool vars_stop(uint64_t, uint64_t);
bool vars_submit(uint64_t, uint64_t, uint64_t *);
bool vars_swr_init(uint64_t, uint64_t *);
bool vars_wanted(uint64_t, uint64_t *);
#endif
