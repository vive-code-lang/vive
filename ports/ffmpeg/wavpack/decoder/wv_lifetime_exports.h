/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_LIFETIME_EXPORTS_H
#define VIVE_WV_LIFETIME_EXPORTS_H
#include <stdbool.h>
#include <stdint.h>
bool vive_wv_flush_state(uint64_t);
bool vive_wv_reset_refs(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_copy_thread(uint64_t, uint64_t, uint64_t);
bool vive_wv_finish_thread(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_wv_open_pool(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_add_block(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_close_state(uint64_t, uint64_t);
bool ff_vive_wv_peek_ref(uint64_t context, uint64_t slot, uint64_t *value);
bool ff_vive_wv_store_ref(uint64_t context, uint64_t slot, uint64_t value);
bool ff_vive_wv_take_ref(uint64_t context, uint64_t slot, uint64_t *value);
bool ff_vive_wv_ref(uint64_t value, uint64_t *copy);
bool ff_vive_wv_unref_object(uint64_t value);
bool ff_vive_wv_dsd_count(uint64_t context, uint64_t channels);
bool ff_vive_wv_new_dsd(uint64_t size, uint64_t *value);
bool ff_vive_wv_seed_channel(uint64_t value, uint64_t index, uint64_t seed);
bool ff_vive_wv_dsd_table(uint64_t context);
bool ff_vive_wv_new_epoch(uint64_t context, uint64_t *value);
bool ff_vive_wv_finish_thread(uint64_t context);
bool ff_vive_wv_open_context(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_new_pool(uint64_t context, uint64_t *value);
bool ff_vive_wv_store_pool(uint64_t context, uint64_t value);
bool ff_vive_wv_take_pool(uint64_t context, uint64_t *value);
bool ff_vive_wv_end_pool(uint64_t value);
bool ff_vive_wv_frame_array(uint64_t context, uint64_t size, uint64_t *allocated);
bool ff_vive_wv_new_block(uint64_t context, uint64_t *value);
bool ff_vive_wv_store_block(uint64_t context, uint64_t index, uint64_t count, uint64_t value);
bool ff_vive_wv_take_block(uint64_t context, uint64_t index, uint64_t *value);
bool ff_vive_wv_free_block(uint64_t value);
bool ff_vive_wv_end_blocks(uint64_t context);
#endif
