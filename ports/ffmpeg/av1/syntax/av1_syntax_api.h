/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_API_H
#define VIVE_AV1_SYNTAX_API_H
#include "cbs_instance.h"
#include "av1_syntax_tiles_api.h"
#include "av1_syntax_spelling_api.h"
#include "av1_syntax_controls_api.h"
#include "av1_syntax_frame_api.h"
#include "av1_syntax_metadata_api.h"

#define AV1_SYNTAX_WIRE VIVE_CBS_HOST(av1_syntax_wire)
#define AV1_SYNTAX_GET VIVE_CBS_HOST(av1_syntax_get)
#define AV1_SYNTAX_SET VIVE_CBS_HOST(av1_syntax_set)
#define AV1_SYNTAX_INFER VIVE_CBS_HOST(av1_syntax_infer)
#define AV1_SYNTAX_FIXED VIVE_CBS_HOST(av1_syntax_fixed)
#define AV1_SYNTAX_DELTA_BIT VIVE_CBS_HOST(av1_syntax_delta_bit)
#define AV1_SYNTAX_DELTA_VALUE VIVE_CBS_HOST(av1_syntax_delta_value)
bool AV1_SYNTAX_WIRE(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool AV1_SYNTAX_GET(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool AV1_SYNTAX_SET(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool AV1_SYNTAX_INFER(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool AV1_SYNTAX_DELTA_BIT(uint64_t, uint64_t, uint64_t *);
bool AV1_SYNTAX_DELTA_VALUE(uint64_t, uint64_t, uint64_t *);
bool AV1_SYNTAX_FIXED(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
