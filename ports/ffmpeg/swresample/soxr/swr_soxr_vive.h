/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_SOXR_H
#define VIVE_SWR_SOXR_H
#include <stdbool.h>
#include <stdint.h>

bool vive_swr_soxr_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_soxr_destroy(uint64_t, uint64_t *);
bool vive_swr_soxr_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_swr_soxr_flush(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_swr_soxr_delay(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_soxr_out_samples(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_soxr_initial(uint64_t *);

bool ff_sx_specs(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_sx_set_band(uint64_t, uint64_t);
bool ff_sx_release(uint64_t);
bool ff_sx_create(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_sx_error_log(uint64_t);
bool ff_sx_channels(uint64_t, uint64_t, uint64_t *);
bool ff_sx_latch(uint64_t, uint64_t, uint64_t *);
bool ff_sx_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_sx_latency(uint64_t, uint64_t *);
bool ff_sx_flush_input(uint64_t);
bool ff_sx_drain_zero(uint64_t);
bool ff_sx_buffered(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_sx_bind_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_sx_submit_all(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_sx_clear_buffer(uint64_t);
#endif
