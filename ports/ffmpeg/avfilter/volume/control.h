/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_VOLUME_CONTROL_H
#define VIVE_AVFILTER_VOLUME_CONTROL_H
#include <stdbool.h>
#include <stdint.h>

bool vvc_parse(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvc_install(uint64_t, uint64_t);
bool vvc_evaluate(uint64_t, uint64_t *);
bool vvc_invalid_gain(uint64_t, uint64_t);
bool vvc_evaluated(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvc_report_gain(uint64_t, uint64_t);
bool vvc_use_kernel(uint64_t, uint64_t);
bool vvc_fixed_kernels(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvc_set_variable(uint64_t, uint64_t, uint64_t);
bool vvc_configured(uint64_t);
bool vvc_replay_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvc_remove_replay(uint64_t);
bool vvc_replayed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvc_set_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvol_frame_controls(uint64_t, uint64_t);

bool vive_volume_formats(uint64_t, uint64_t *);
bool vive_volume_init_expr(uint64_t, uint64_t, uint64_t *);
bool vive_volume_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);
bool vive_volume_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t *);
bool vive_volume_control_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
