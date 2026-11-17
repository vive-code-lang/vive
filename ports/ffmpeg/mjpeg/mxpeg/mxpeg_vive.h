/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXPEG_H
#define VIVE_MXPEG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_mxp_get(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_mxp_dsp(uint64_t);
bool ff_vive_mxp_new_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_free_frame(uint64_t, uint64_t);
bool ff_vive_mxp_select(uint64_t, uint64_t);
bool ff_vive_mxp_open_jpeg(uint64_t, uint64_t *);
bool ff_vive_mxp_close_jpeg(uint64_t);
bool ff_vive_mxp_free_mask(uint64_t, uint64_t);
bool ff_vive_mxp_new_mask(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_update_mask(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_note(uint64_t, uint64_t);
bool ff_vive_mxp_bind(uint64_t, uint64_t, uint64_t);
bool ff_vive_mxp_skip(uint64_t, uint64_t);
bool ff_vive_mxp_tell(uint64_t, uint64_t *);
bool ff_vive_mxp_marker(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_shape(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxp_plane(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mxp_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxp_mark_frame(uint64_t, uint64_t);
bool ff_vive_mxp_reference(uint64_t, uint64_t);
bool ff_vive_mxp_frame_ref(uint64_t, uint64_t *);
bool ff_vive_mxp_output(uint64_t, uint64_t);

bool vive_mxpeg_init(uint64_t, uint64_t, uint64_t *);
bool vive_mxpeg_close(uint64_t);
bool vive_mxpeg_frame(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mxpeg_accumulate(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
#endif
