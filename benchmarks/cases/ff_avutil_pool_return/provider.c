/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pool.h"
#include <stdbool.h>
typedef uint64_t W;
static AvPool *pool(W p) {return (AvPool *)(uintptr_t)p;}
static AvEntry *entry(W e) {return (AvEntry *)(uintptr_t)e;}
bool vive_pool_entry_pool(W e,W *p) {*p=(uintptr_t)entry(e)->pool;return true;}
bool vive_pool_lock(W p) {return !pthread_mutex_lock(pool(p)->mutex);}
bool vive_pool_unlock(W p) {return !pthread_mutex_unlock(pool(p)->mutex);}
bool vive_pool_cache_push(W p,W e) {entry(e)->next=pool(p)->head;pool(p)->head=entry(e);return true;}
bool vive_pool_count_down(W p,W *old) {*old=__atomic_fetch_sub(&pool(p)->references,1,__ATOMIC_ACQ_REL);return true;}
bool vive_pool_cache_pop(W p,W *e) {*e=(uintptr_t)av_pop(pool(p));return true;}
bool vive_pool_free_data(W e) {++*entry(e)->drops;free(entry(e)->bytes);return true;}
bool vive_pool_free_entry(W e) {free(entry(e));return true;}
bool vive_pool_destroy_mutex(W p) {return !pthread_mutex_destroy(pool(p)->mutex);}
bool vive_pool_finalize(W p) {++*pool(p)->closed;return true;}
bool vive_pool_free_shell(W p) {free(pool(p)->mutex);free(pool(p));return true;}
