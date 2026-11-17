/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_ENGINE_H
#define VIVE_SWR_ENGINE_H

#include "vive_swr.h"

int swri_vive_float_layout(const ResampleContext *c, int linear);

bool vive_swr_delay(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t, uint64_t *);
bool vive_swr_out_bound(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swr_reflect(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
