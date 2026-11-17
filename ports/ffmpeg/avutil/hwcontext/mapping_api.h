/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HWCONTEXT_MAPPING_API_H
#define VIVE_HWCONTEXT_MAPPING_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_hwm_frame_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_hwm_data(uint64_t, uint64_t *);
bool ff_hwm_origin(uint64_t, uint64_t *);
bool ff_hwm_context_formats(uint64_t, uint64_t *, uint64_t *);
bool ff_hwm_context_size(uint64_t, uint64_t *, uint64_t *);
bool ff_hwm_frame_size(uint64_t, uint64_t *, uint64_t *);
bool ff_hwm_set_size(uint64_t, uint64_t, uint64_t);
bool ff_hwm_set_format(uint64_t, uint64_t);
bool ff_hwm_query_callback(uint64_t, uint64_t *);
bool ff_hwm_call_query(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_first_format(uint64_t, uint64_t *);
bool ff_hwm_release_formats(uint64_t);
bool ff_hwm_transfer_from(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_transfer_to(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_diagnostic(uint64_t, uint64_t);
bool ff_hwm_frame_new(uint64_t *);
bool ff_hwm_frame_free(uint64_t);
bool ff_hwm_frame_buffer(uint64_t, uint64_t *);
bool ff_hwm_move_frame(uint64_t, uint64_t);
bool vive_hwmap_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hwmap_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_descriptor_new(uint64_t *);
bool ff_hwm_set_source(uint64_t, uint64_t);
bool ff_hwm_frame_ref(uint64_t, uint64_t, uint64_t *);
bool ff_hwm_retain(uint64_t, uint64_t *);
bool ff_hwm_set_owner(uint64_t, uint64_t);
bool ff_hwm_set_unmap(uint64_t, uint64_t, uint64_t);
bool ff_hwm_wrap(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_unmap_callback(uint64_t, uint64_t *);
bool ff_hwm_call_unmap(uint64_t, uint64_t, uint64_t);
bool ff_hwm_free_source(uint64_t);
bool ff_hwm_free_owner(uint64_t);
bool ff_hwm_free_descriptor(uint64_t);
bool vive_hwmap_release(uint64_t, uint64_t);
bool vive_hwmap_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_source_of(uint64_t, uint64_t *);
bool ff_hwm_frame_replace(uint64_t, uint64_t, uint64_t *);
bool ff_hwm_map_callbacks(uint64_t, uint64_t *, uint64_t *);
bool ff_hwm_call_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_detach(uint64_t, uint64_t);
bool ff_hwm_unref_frame(uint64_t);
bool ff_hwm_restore_state(uint64_t, uint64_t, uint64_t);
bool vive_hwmap_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_device_of(uint64_t, uint64_t *);
bool ff_hwm_publish(uint64_t, uint64_t);
bool ff_hwm_new_context(uint64_t, uint64_t *);
bool ff_hwm_set_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hwm_set_parent(uint64_t, uint64_t);
bool ff_hwm_set_map_flags(uint64_t, uint64_t);
bool ff_hwm_derive_callbacks(uint64_t, uint64_t *, uint64_t *);
bool ff_hwm_call_derive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwm_free_parent(uint64_t);
bool ff_hwm_free_ref(uint64_t);
bool vive_hwmap_derive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hwmap_replace(uint64_t, uint64_t, uint64_t *);
#endif
