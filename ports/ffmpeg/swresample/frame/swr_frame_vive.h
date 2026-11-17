/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* AVFrame and SwrContext remain opaque to the checked frame controller. */
#ifndef VIVE_SWR_FRAME_H
#define VIVE_SWR_FRAME_H

#include <stdbool.h>
#include <stdint.h>

bool vive_swr_frame_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_frame_convert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_swrf_close(uint64_t);
bool ff_swrf_initialized(uint64_t, uint64_t *);
bool ff_swrf_init(uint64_t, uint64_t *);
bool ff_swrf_copy_layout(uint64_t, uint64_t, uint64_t *);
bool ff_swrf_release_layout(uint64_t);
bool ff_swrf_set_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_swrf_set_number(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_swrf_config_error(uint64_t);
bool ff_swrf_format(uint64_t, uint64_t *, uint64_t *);
bool ff_swrf_current(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_swrf_rates(uint64_t, uint64_t *, uint64_t *);
bool ff_swrf_view(uint64_t, uint64_t *, uint64_t *);
bool ff_swrf_storage(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_swrf_set_samples(uint64_t, uint64_t);
bool ff_swrf_delay(uint64_t, uint64_t, uint64_t *);
bool ff_swrf_allocate(uint64_t, uint64_t *);
bool ff_swrf_convert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
