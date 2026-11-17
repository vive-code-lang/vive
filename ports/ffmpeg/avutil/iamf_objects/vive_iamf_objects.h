/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_IAMF_OBJECTS_H
#define VIVE_FFMPEG_IAMF_OBJECTS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ff_iamf_new_root(uint64_t, uint64_t, uint64_t *);
bool vive_ff_iamf_add_child(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_iamf_get_child(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_iamf_class_step(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ff_iamf_parameter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_iamf_drop_audio(uint64_t, uint64_t);
bool vive_ff_iamf_drop_mix(uint64_t, uint64_t);

bool ff_vive_iamf_pointer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iamf_set_pointer(uint64_t, uint64_t, uint64_t);
bool ff_vive_iamf_field(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iamf_allocate(uint64_t, uint64_t *);
bool ff_vive_iamf_defaults(uint64_t);
bool ff_vive_iamf_count(uint64_t, uint64_t *);
bool ff_vive_iamf_set_count(uint64_t, uint64_t);
bool ff_vive_iamf_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_iamf_block_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_iamf_define(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_iamf_set_size(uint64_t, uint64_t);
bool ff_vive_iamf_drop_options(uint64_t);
bool ff_vive_iamf_release(uint64_t);
bool ff_vive_iamf_release_slot(uint64_t);
bool ff_vive_iamf_audio_edges(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_iamf_mix_edges(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_iamf_submix_edges(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
