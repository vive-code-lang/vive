/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_SEI_FRAME_ABI_H
#define VIVE_H26X_SEI_FRAME_ABI_H

#include <stdbool.h>
#include <stdint.h>

bool vive_sei_frame(uint64_t, uint64_t *);
bool ff_vive_csei_frame_codec(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_packing(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_stereo(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_csei_frame_orientation(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_matrix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_csei_frame_has_caption(uint64_t, uint64_t *);
bool ff_vive_csei_frame_add_caption(uint64_t, uint64_t *);
bool ff_vive_csei_frame_forget_caption(uint64_t);
bool ff_vive_csei_frame_unref_caption(uint64_t);
bool ff_vive_csei_frame_mark_caption(uint64_t);
bool ff_vive_csei_frame_afd(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_add_afd(uint64_t, uint64_t, uint64_t *);
bool ff_vive_csei_frame_clear_afd(uint64_t);
bool ff_vive_csei_frame_has_lcevc(uint64_t, uint64_t *);
bool ff_vive_csei_frame_lcevc(uint64_t, uint64_t *);
bool ff_vive_csei_frame_model_present(uint64_t, uint64_t *);
bool ff_vive_csei_frame_add_model(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_model_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_model_colour(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_vui(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_csei_frame_set_depth(uint64_t, uint64_t, uint64_t);
bool ff_vive_csei_frame_set_range(uint64_t, uint64_t);
bool ff_vive_csei_frame_set_colour(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_csei_frame_parameters(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_csei_frame_retain_model(uint64_t, uint64_t);
bool ff_vive_csei_frame_aom(uint64_t, uint64_t *);

#endif
