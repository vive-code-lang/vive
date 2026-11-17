/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HWCONTEXT_FRAMES_API_H
#define VIVE_HWCONTEXT_FRAMES_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hframes_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hframes_release(uint64_t);
bool vive_hframes_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hframes_get(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_hf_bind_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hf_close_pool(uint64_t);
bool ff_vive_hf_dimensions(uint64_t, uint64_t *);
bool ff_vive_hf_drop_device(uint64_t);
bool ff_vive_hf_drop_private(uint64_t);
bool ff_vive_hf_drop_source(uint64_t);
bool ff_vive_hf_extend_frame(uint64_t);
bool ff_vive_hf_format_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hf_free_bytes(uint64_t);
bool ff_vive_hf_free_frame(uint64_t);
bool ff_vive_hf_free_slot(uint64_t, uint64_t);
bool ff_vive_hf_free_user(uint64_t);
bool ff_vive_hf_get_driver(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hf_get_source(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hf_hold(uint64_t, uint64_t, uint64_t);
bool ff_vive_hf_hooks(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hf_init_driver(uint64_t, uint64_t *);
bool ff_vive_hf_map_failed(uint64_t, uint64_t);
bool ff_vive_hf_map_source(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hf_new_frame(uint64_t *);
bool ff_vive_hf_pool_count(uint64_t, uint64_t *);
bool ff_vive_hf_pools(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hf_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_hf_publish_pool(uint64_t, uint64_t);
bool ff_vive_hf_retain(uint64_t, uint64_t *);
bool ff_vive_hf_set_format(uint64_t, uint64_t);
bool ff_vive_hf_slots(uint64_t, uint64_t *);
bool ff_vive_hf_unbind_frame(uint64_t);
bool ff_vive_hf_uninit_driver(uint64_t);
bool ff_vive_hf_unref(uint64_t);
bool ff_vive_hf_unsupported(uint64_t);
bool ff_vive_hf_wrap(uint64_t, uint64_t *);
bool ff_vive_hf_zero(uint64_t, uint64_t *);

#endif
