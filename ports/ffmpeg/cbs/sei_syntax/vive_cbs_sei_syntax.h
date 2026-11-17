/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_SEI_SYNTAX_H
#define VIVE_CBS_SEI_SYNTAX_H
#include <stdbool.h>
#include <stdint.h>

bool ff_csei_bad_size(uint64_t, uint64_t);
bool ff_csei_bad_user(uint64_t, uint64_t);
bool ff_csei_begin(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_csei_count(uint64_t, uint64_t *);
bool ff_csei_descriptor(uint64_t, uint64_t, uint64_t *);
bool ff_csei_end(uint64_t, uint64_t);
bool ff_csei_filler_size(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_csei_header(uint64_t, uint64_t);
bool ff_csei_load(uint64_t, uint64_t, uint64_t *);
bool ff_csei_member(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_csei_message(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_csei_more(uint64_t, uint64_t *);
bool ff_csei_new_payload(uint64_t);
bool ff_csei_peek(uint64_t, uint64_t *);
bool ff_csei_position(uint64_t, uint64_t *);
bool ff_csei_raw_area(uint64_t, uint64_t, uint64_t);
bool ff_csei_raw_field(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_csei_remaining(uint64_t, uint64_t *);
bool ff_csei_reset(uint64_t);
bool ff_csei_restore(uint64_t);
bool ff_csei_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_csei_save(uint64_t, uint64_t);
bool ff_csei_set_extension(uint64_t, uint64_t);
bool ff_csei_set_size(uint64_t, uint64_t);
bool ff_csei_tail(uint64_t, uint64_t, uint64_t *);
bool ff_csei_token(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_csei_user_byte(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_csei_user_length(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_csei_user_region(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_csei_ambient(uint64_t);
bool vive_csei_extension_length(uint64_t, uint64_t, uint64_t *);
bool vive_csei_filler(uint64_t, uint64_t, uint64_t);
bool vive_csei_frame_field(uint64_t);
bool vive_csei_grain(uint64_t);
bool vive_csei_hash(uint64_t);
bool vive_csei_light(uint64_t);
bool vive_csei_list(uint64_t, uint64_t);
bool vive_csei_mastering(uint64_t);
bool vive_csei_message(uint64_t, uint64_t);
bool vive_csei_orientation(uint64_t);
bool vive_csei_packing(uint64_t);
bool vive_csei_registered(uint64_t, uint64_t, uint64_t);
bool vive_csei_transfer(uint64_t);
bool vive_csei_unregistered(uint64_t, uint64_t, uint64_t);
#endif
