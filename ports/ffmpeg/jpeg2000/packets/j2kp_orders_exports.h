/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KP_ORDERS_EXPORTS_H
#define VIVE_J2KP_ORDERS_EXPORTS_H

#include <stdbool.h>
#include <stdint.h>

bool ff_j2kp_tile_bounds(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_component_grid(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_resolution_grid(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_poc(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_next_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_log_order(uint64_t, uint64_t);
bool ff_j2kp_log_step(uint64_t, uint64_t);
bool ff_j2kp_log_precinct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2kp_orders(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t *, uint64_t *);
#endif
#endif
