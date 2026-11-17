/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_FRAME_H
#define VIVE_SWS_FRAME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_add_range(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_frame_alignment(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_frame_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_frame_end(uint64_t, uint64_t);
bool vive_sws_frame_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_frame_receive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *);
bool ff_vive_sws_range_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_ranges_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_range_replace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_retain_source(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_has_output(uint64_t, uint64_t *);
bool ff_vive_sws_allocate_output(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_retain_output(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_unref_output(uint64_t);
bool ff_vive_sws_release_retained(uint64_t, uint64_t);
bool ff_vive_sws_clear_ranges(uint64_t);
bool ff_vive_sws_frame_ranges(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_bad_alignment(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_run_jobs(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_job_error(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_reset_errors(uint64_t, uint64_t);
bool ff_vive_sws_output_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_run_slice(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
