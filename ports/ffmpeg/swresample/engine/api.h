/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_ENGINE_API_H
#define VIVE_SWR_ENGINE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swr_engine_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *);
bool vive_swr_engine_compensate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_engine_flush(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_engine_head(uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
bool vive_swr_engine_copy(const uint8_t *, size_t, uint8_t *, size_t);

bool ff_swe_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_swe_rates(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                  uint64_t *, uint64_t *);
bool ff_swe_position(uint64_t, uint64_t *, uint64_t *);
bool ff_swe_set_position(uint64_t, uint64_t, uint64_t);
bool ff_swe_set_distance(uint64_t, uint64_t);
bool ff_swe_set_rate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swe_rebuild(uint64_t, uint64_t *);
bool ff_swe_layout(uint64_t, uint64_t, uint64_t *);
bool ff_swe_planes(uint64_t, uint64_t *, uint64_t *);
bool ff_swe_point(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_swe_integer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_swe_float(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_swe_read_count(uint64_t, uint64_t *);
bool ff_swe_write_count(uint64_t, uint64_t);
bool ff_swe_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_swe_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swe_reflect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
