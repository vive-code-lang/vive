/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_CBS_H
#define VIVE_LCEVC_CBS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_lcbs_append_units(uint64_t, uint64_t *);
bool ff_vive_lcbs_array(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lcbs_block(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcbs_borrow_encoded(uint64_t, uint64_t);
bool ff_vive_lcbs_clear_row(uint64_t, uint64_t);
bool ff_vive_lcbs_copy_rows(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lcbs_count(uint64_t, uint64_t);
bool ff_vive_lcbs_drop_extra(uint64_t, uint64_t);
bool ff_vive_lcbs_drop_payload(uint64_t, uint64_t);
bool ff_vive_lcbs_free_buffer(uint64_t);
bool ff_vive_lcbs_free_rows(uint64_t);
bool ff_vive_lcbs_insert(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcbs_install_rows(uint64_t, uint64_t);
bool ff_vive_lcbs_list(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lcbs_make_content(uint64_t, uint64_t *);
bool ff_vive_lcbs_mp4(uint64_t);
bool ff_vive_lcbs_open_bits(uint64_t, uint64_t *);
bool ff_vive_lcbs_read(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcbs_read_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lcbs_reserve_rows(uint64_t, uint64_t);
bool ff_vive_lcbs_retain(uint64_t);
bool ff_vive_lcbs_shift_rows(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lcbs_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lcbs_store(uint64_t, uint64_t);
bool ff_vive_lcbs_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcbs_unknown(uint64_t);
bool ff_vive_lcbs_unref(uint64_t, uint64_t);
bool ff_vive_lcbs_version(uint64_t, uint64_t);
bool ff_vive_lcbs_width(uint64_t, uint64_t);
bool ff_vive_lcbs_write(uint64_t, uint64_t *);
bool ff_vive_lcbs_yield(uint64_t, uint64_t);

bool vive_lcbs_add_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcbs_delete_blocks(uint64_t, uint64_t, uint64_t);
bool vive_lcbs_descriptor(uint64_t, uint64_t *, uint64_t *);
bool vive_lcbs_finalizer(uint64_t, uint64_t *);
bool vive_lcbs_find_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcbs_free_list(uint64_t, uint64_t);
bool vive_lcbs_insert_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_lcbs_read_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcbs_release_refs(uint64_t, uint64_t, uint64_t);
bool vive_lcbs_split_fragment(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcbs_write_unit(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
