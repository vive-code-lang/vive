/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_SELECTION_H
#define VIVE_SWS_SELECTION_H
#include <stdbool.h>
#include <stdint.h>
#include "swscale_routes.h"
#define VIVE_DECLARE(name, fn) bool ff_vive_choose_##name(uint64_t);
VIVE_SWS_ROUTES(VIVE_DECLARE)
#undef VIVE_DECLARE
bool ff_vive_choose_yuv_rgb(uint64_t);
bool vive_sws_choose_unscaled(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_copy_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_unscaled_yuv(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_unscaled_rgb(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_unscaled_layout(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_unscaled_copy_traits(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_unscaled_endian(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_unscaled_rgb_converter(uint64_t, uint64_t *);
bool ff_vive_unscaled_alignment(uint64_t, uint64_t);
bool ff_vive_unscaled_bayer_message(uint64_t);
#endif
