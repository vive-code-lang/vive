/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_OPTIONS_H
#define VIVE_CODEC_OPTIONS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_cx_allocate(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_cx_category(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_cx_child(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_cx_child_class(uint64_t x0, uint64_t *result);
bool vive_cx_free(uint64_t x0);
bool vive_cx_media_flags(uint64_t x0, uint64_t *result);
bool vive_cx_name(uint64_t x0, uint64_t *result);
bool ff_vive_cx_apply_override(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cx_callbacks(uint64_t);
bool ff_vive_cx_clear_layout(uint64_t);
bool ff_vive_cx_close(uint64_t);
bool ff_vive_cx_codec(uint64_t, uint64_t *);
bool ff_vive_cx_decoder(uint64_t, uint64_t *);
bool ff_vive_cx_defaults(uint64_t, uint64_t);
bool ff_vive_cx_free(uint64_t);
bool ff_vive_cx_identity(uint64_t, uint64_t);
bool ff_vive_cx_init_private(uint64_t, uint64_t);
bool ff_vive_cx_initial_values(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cx_name(uint64_t, uint64_t *);
bool ff_vive_cx_new(uint64_t *);
bool ff_vive_cx_new_private(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cx_next(uint64_t, uint64_t *);
bool ff_vive_cx_nomem(uint64_t *);
bool ff_vive_cx_null_name(uint64_t *);
bool ff_vive_cx_override_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cx_overrides(uint64_t, uint64_t *);
bool ff_vive_cx_private(uint64_t, uint64_t *);
bool ff_vive_cx_private_class(uint64_t, uint64_t *);
bool ff_vive_cx_private_size(uint64_t, uint64_t *);
bool ff_vive_cx_release_chroma_intra_matrix(uint64_t);
bool ff_vive_cx_release_extradata(uint64_t);
bool ff_vive_cx_release_inter_matrix(uint64_t);
bool ff_vive_cx_release_intra_matrix(uint64_t);
bool ff_vive_cx_release_rc_override(uint64_t);
bool ff_vive_cx_release_subtitle_header(uint64_t);
bool ff_vive_cx_require_override(uint64_t);
bool ff_vive_cx_take(uint64_t, uint64_t *);
#endif
