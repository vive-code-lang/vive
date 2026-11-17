/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_FILTERGRAPH_H
#define VIVE_FFPLAY_FILTERGRAPH_H
#include <stdbool.h>
#include <stdint.h>
bool vive_ffplay_filtergraph(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_ffplay_vfilters_configure(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_ffplay_vfilters_rotation(uint64_t,uint64_t *);
#endif
