/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_ENCODER_SEARCH_SETUP_API_H
#define VIVE_SNOW_ENCODER_SEARCH_SETUP_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vses_epzs(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vses_limits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_node(uint64_t, uint64_t, uint64_t *);
bool vses_parameters(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vses_predictors(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_previous(uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_reference(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_samples(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vses_score(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vses_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_strides(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vses_subpel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_search_intra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_snow_search_motion(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_snow_search_penalty(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_search_samples(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
