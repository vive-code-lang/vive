/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_MVS_TEMPORAL_API_H
#define VIVE_HEVC_MVS_TEMPORAL_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_mvs_col_table(uint64_t job, uint64_t *present);
bool ff_vive_mvs_col_context(uint64_t job, uint64_t *poc, uint64_t *col_poc,
                             uint64_t *list, uint64_t *threaded,
                             uint64_t *count0, uint64_t *count1);
bool ff_vive_mvs_col_await(uint64_t job, uint64_t row);
bool ff_vive_mvs_col_prediction(uint64_t job, uint64_t pu_x, uint64_t pu_y, uint64_t *flags);
bool ff_vive_mvs_col_source(uint64_t job, uint64_t x, uint64_t y, uint64_t pu_x,
                            uint64_t pu_y, uint64_t list, uint64_t *vector,
                            uint64_t *ref_poc, uint64_t *longterm);
#endif
