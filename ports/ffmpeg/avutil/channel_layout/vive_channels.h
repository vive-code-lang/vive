/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_CHANNELS_H
#define VIVE_AVUTIL_CHANNELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_channel_parse(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_channel_text(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);

bool vive_channel_at(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_index(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_valid(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_subset(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_compare(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_ambi_order(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_retype(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

bool vive_channel_index_string(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_channel_standard_lookup(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_mask_count(uint64_t, uint64_t *);
bool vive_channel_setup_map(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_populate(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_channel_copy_entries(const uint8_t *, size_t, uint8_t *, size_t);

bool vive_channel_uninit(uint64_t);
bool vive_channel_copy(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_custom(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_apply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_standard_next(uint64_t, uint64_t, uint64_t *);
bool vive_channel_can_print(uint64_t, uint64_t);
bool vive_channel_print_length(uint64_t, uint64_t *);

bool vive_channel_describe(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_channel_from_text(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channel_join(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);

bool ff_vive_channel_append_item(uint64_t);
bool ff_vive_channel_canonicalize(uint64_t, uint64_t, uint64_t);
bool ff_vive_channel_close_list(uint64_t);
bool ff_vive_channel_commit_items(uint64_t, uint64_t *);
bool ff_vive_channel_copy_map(uint64_t, uint64_t);
bool ff_vive_channel_copy_record(uint64_t, uint64_t);
bool ff_vive_channel_drop_extra(uint64_t);
bool ff_vive_channel_drop_items(uint64_t);
bool ff_vive_channel_empty(uint64_t);
bool ff_vive_channel_fill_join(uint64_t, uint64_t, uint64_t *);
bool ff_vive_channel_free_map(uint64_t);
bool ff_vive_channel_materialize(uint64_t);
bool ff_vive_channel_new_custom(uint64_t, uint64_t);
bool ff_vive_channel_new_join(uint64_t, uint64_t);
bool ff_vive_channel_new_map(uint64_t, uint64_t);
bool ff_vive_channel_open_list(uint64_t, uint64_t);
bool ff_vive_channel_order_of(uint64_t, uint64_t *);
bool ff_vive_channel_publish_custom(uint64_t);
bool ff_vive_channel_put_char(uint64_t, uint64_t);
bool ff_vive_channel_put_id(uint64_t, uint64_t);
bool ff_vive_channel_put_standard(uint64_t, uint64_t);
bool ff_vive_channel_put_text(uint64_t, const uint8_t *, size_t);
bool ff_vive_channel_put_word(uint64_t, uint64_t);
bool ff_vive_channel_read_extra(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_channel_read_token(uint64_t, uint64_t, uint64_t *);
bool ff_vive_channel_replace_fields(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_channel_save_token(uint64_t, uint64_t, uint64_t);
bool ff_vive_channel_set_count(uint64_t, uint64_t);
bool ff_vive_channel_set_default(uint64_t, uint64_t, uint64_t *);
bool ff_vive_channel_set_errno(uint64_t, uint64_t);
bool ff_vive_channel_set_fields(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_channel_take_token(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_channel_uninit_job(uint64_t);
bool ff_vive_channel_use_standard(uint64_t, uint64_t);
bool ff_vive_channel_zero_layout(uint64_t);

#endif
