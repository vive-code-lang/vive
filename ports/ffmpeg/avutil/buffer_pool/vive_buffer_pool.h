/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BUFFER_POOL_H
#define VIVE_BUFFER_POOL_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_pool_init(uint64_t size, uint64_t opaque, uint64_t simple, uint64_t contextual, uint64_t done, uint64_t *pool);
bool vive_pool_get(uint64_t pool, uint64_t *ref);
bool vive_pool_uninit(uint64_t slot, uint64_t *result);
bool vive_pool_return(uint64_t entry, uint64_t *result);
bool vive_pool_opaque(uint64_t ref, uint64_t *opaque);
bool vive_pool_last_release(uint64_t prior, uint64_t *last);
#endif

/* The registered FFmpeg object supplies these private, word-only host leaves. */
bool ff_vive_pool_alloc_context(uint64_t, uint64_t *);
bool ff_vive_pool_alloc_simple(uint64_t, uint64_t *);
bool ff_vive_pool_allocator_kind(uint64_t, uint64_t *);
bool ff_vive_pool_attach_cached(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pool_bind_entry(uint64_t, uint64_t, uint64_t);
bool ff_vive_pool_cache_head(uint64_t, uint64_t *);
bool ff_vive_pool_cache_pop(uint64_t, uint64_t *);
bool ff_vive_pool_cache_push(uint64_t, uint64_t);
bool ff_vive_pool_claim_slot(uint64_t, uint64_t *);
bool ff_vive_pool_commit_cached(uint64_t, uint64_t);
bool ff_vive_pool_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pool_count_down(uint64_t, uint64_t *);
bool ff_vive_pool_count_up(uint64_t);
bool ff_vive_pool_destroy_mutex(uint64_t);
bool ff_vive_pool_discard_ref(uint64_t);
bool ff_vive_pool_entry_new(uint64_t *);
bool ff_vive_pool_entry_pool(uint64_t, uint64_t *);
bool ff_vive_pool_finalize(uint64_t);
bool ff_vive_pool_free_data(uint64_t);
bool ff_vive_pool_free_entry(uint64_t);
bool ff_vive_pool_free_shell(uint64_t);
bool ff_vive_pool_init_mutex(uint64_t);
bool ff_vive_pool_lock(uint64_t);
bool ff_vive_pool_ref_entry(uint64_t, uint64_t *);
bool ff_vive_pool_shell_abandon(uint64_t);
bool ff_vive_pool_shell_new(uint64_t *);
bool ff_vive_pool_unlock(uint64_t);
bool ff_vive_pool_user_data(uint64_t, uint64_t *);
#endif
