/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RATE_PLANS_H
#define VIVE_RATE_PLANS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vrp_adaptive(uint64_t, uint64_t, uint64_t *);
bool vrp_adaptive_profile(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vrp_available(uint64_t, uint64_t, uint64_t *);
bool vrp_buffer(uint64_t, uint64_t);
bool vrp_buffer_profile(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vrp_check_filter(uint64_t);
bool vrp_check_picture(uint64_t, uint64_t);
bool vrp_diagnostics(uint64_t, uint64_t, uint64_t);
bool vrp_diff(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vrp_entries(uint64_t, uint64_t, uint64_t *);
bool vrp_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vrp_equation(uint64_t, uint64_t *);
bool vrp_expected(uint64_t, uint64_t, uint64_t);
bool vrp_field(uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_fps(uint64_t, uint64_t *);
bool vrp_free_work(uint64_t);
bool vrp_get_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vrp_kind(uint64_t, uint64_t, uint64_t *);
bool vrp_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_modify(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vrp_new_q(uint64_t, uint64_t, uint64_t *);
bool vrp_picture_profile(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vrp_predict(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vrp_put_sums(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_read_stats(uint64_t, uint64_t *, uint64_t *);
bool vrp_recent(uint64_t, uint64_t, uint64_t);
bool vrp_release(uint64_t, uint64_t);
bool vrp_reset_kind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_scan_float(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vrp_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vrp_seed_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_set_kind(uint64_t, uint64_t, uint64_t);
bool vrp_set_wanted(uint64_t, uint64_t);
bool vrp_short(uint64_t, uint64_t);
bool vrp_skipped(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_sums(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vrp_trace_step(uint64_t, uint64_t, uint64_t, uint64_t);
bool vrp_use(uint64_t, uint64_t);
bool vrp_vbv(uint64_t, uint64_t, uint64_t *);
bool vrp_wanted(uint64_t, uint64_t *, uint64_t *);
bool vrp_work(uint64_t, uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rc_plan_read_stats(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_rc_plan_open(uint64_t, uint64_t, uint64_t *);
bool vive_rc_plan_pass2(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_rc_plan_close(uint64_t);
#endif
#endif
