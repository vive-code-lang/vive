/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_SCHEDULE_H
#define VIVE_SWS_SCHEDULE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_schedule(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_fill_alpha(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_schedule_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                                uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_schedule_input(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_schedule_prepare(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_schedule_bind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_schedule_alpha(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_schedule_output_alpha(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_schedule_store(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_row_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                              uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_row_stages(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_row_windows(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *);
bool ff_vive_sws_row_rebase(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_row_rotate(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_row_process(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_row_dither(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_row_final(uint64_t);
#endif
