/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DPB_STORAGE_H
#define VIVE_VVC_DPB_STORAGE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vds_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vds_set_flags(uint64_t, uint64_t);
bool ff_vds_unref_pixels(uint64_t);
bool ff_vds_unref_grain(uint64_t);
bool ff_vds_unref_ref(uint64_t, uint64_t);
bool ff_vds_forget_lists(uint64_t);
bool ff_vds_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vds_occupied(uint64_t, uint64_t *);
bool ff_vds_retain_ps(uint64_t, uint64_t);
bool ff_vds_lcevc(uint64_t, uint64_t *);
bool ff_vds_transfer_side(uint64_t, uint64_t, uint64_t);
bool ff_vds_buffer(uint64_t, uint64_t);
bool ff_vds_lists(uint64_t, uint64_t);
bool ff_vds_mv_pool(uint64_t, uint64_t);
bool ff_vds_tab_pool(uint64_t, uint64_t);
bool ff_vds_geometry(uint64_t, uint64_t *, uint64_t *);
bool ff_vds_table_size(uint64_t, uint64_t);
bool ff_vds_entry(uint64_t, uint64_t);
bool ff_vds_axis(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vvc_dpb_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_field_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vds_field_flags(uint64_t, uint64_t, uint64_t);
bool ff_vds_progress(uint64_t);
bool ff_vds_hw(uint64_t, uint64_t);
bool ff_vds_full(uint64_t);
bool ff_vds_fallback(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vds_next_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_plane(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vds_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_finish(uint64_t, uint64_t, uint64_t);
bool vive_vds_flags(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vds_unref(uint64_t, uint64_t);
bool vive_vds_clear(uint64_t, uint64_t, uint64_t);
bool vive_vds_alloc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vds_missing(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vds_fill_bytes(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_vds_fill_words(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
