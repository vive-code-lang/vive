/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_abi.h"
#include <stdlib.h>
#include <pthread.h>
#include <stdatomic.h>

typedef struct {
    pthread_mutex_t mutex;
    atomic_size_t shares;
    vv_buffer cell;
} shared_cell;

static shared_cell *shared(uint64_t id) {
    return (shared_cell *)(uintptr_t)id;
}

bool vv_shared_new(vv_buffer cell, uint64_t *id) {
    shared_cell *s = malloc(sizeof *s);
    if (!s) return false;
    if (pthread_mutex_init(&s->mutex, NULL)) { free(s); return false; }
    atomic_init(&s->shares, 1);
    s->cell = cell;
    *id = (uint64_t)(uintptr_t)s;
    return true;
}

bool vv_shared_acquire(uint64_t id) {
    atomic_fetch_add_explicit(&shared(id)->shares, 1, memory_order_relaxed);
    return true;
}

bool vv_shared_release(uint64_t id) {
    atomic_fetch_sub_explicit(&shared(id)->shares, 1, memory_order_release);
    return true;
}

/* Only the unique root can create a handle from zero or close the cell.
   Each release follows all accesses (including unlock) through that handle. */
bool vv_shared_close(uint64_t id, vv_buffer *out) {
    shared_cell *s = shared(id);
    if (atomic_load_explicit(&s->shares, memory_order_acquire)) return false;
    *out = s->cell;
    pthread_mutex_destroy(&s->mutex);
    free(s);
    return true;
}

bool vv_shared_lock(uint64_t id, uint64_t wait, vv_buffer *out) {
    shared_cell *s = shared(id);
    if (wait ? pthread_mutex_lock(&s->mutex) : pthread_mutex_trylock(&s->mutex)) return false;
    *out = s->cell;
    return true;
}

bool vv_shared_unlock(uint64_t id, vv_buffer cell) {
    shared_cell *s = shared(id);
    s->cell = cell;
    pthread_mutex_unlock(&s->mutex);
    return true;
}

typedef struct {
    atomic_size_t refs;
    _Atomic(uint64_t) value;
} atomic_word;

static atomic_word *word(uint64_t id) {
    return (atomic_word *)(uintptr_t)id;
}

bool vv_atomic_new(uint64_t initial, uint64_t *id) {
    atomic_word *a = malloc(sizeof *a);
    if (!a) return false;
    atomic_init(&a->refs, 1);
    atomic_init(&a->value, initial);
    *id = (uint64_t)(uintptr_t)a;
    return true;
}

bool vv_atomic_clone(uint64_t id) {
    atomic_fetch_add_explicit(&word(id)->refs, 1, memory_order_relaxed);
    return true;
}

bool vv_atomic_release(uint64_t id) {
    atomic_word *a = word(id);
    if (atomic_fetch_sub_explicit(&a->refs, 1, memory_order_acq_rel) == 1)
        free(a);
    return true;
}

/* All public operations participate in the C11 sequentially consistent order. */
bool vv_atomic_load(uint64_t id, uint64_t *out) {
    *out = atomic_load(&word(id)->value);
    return true;
}

bool vv_atomic_store(uint64_t id, uint64_t next) {
    atomic_store(&word(id)->value, next);
    return true;
}

#define VV_ATOMIC_UPDATE(name) \
bool vv_atomic_##name(uint64_t id, uint64_t operand, uint64_t *old) { \
    *old = atomic_##name(&word(id)->value, operand); \
    return true; \
}

VV_ATOMIC_UPDATE(exchange)
VV_ATOMIC_UPDATE(fetch_add)
VV_ATOMIC_UPDATE(fetch_sub)
VV_ATOMIC_UPDATE(fetch_and)
VV_ATOMIC_UPDATE(fetch_or)
VV_ATOMIC_UPDATE(fetch_xor)

bool vv_atomic_compare_exchange(uint64_t id, uint64_t expected,
                                uint64_t desired, uint64_t *old) {
    atomic_compare_exchange_strong(&word(id)->value, &expected, desired);
    *old = expected;
    return true;
}
