// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
    pthread_mutex_t mutex;
    uint64_t size, address;
} vv_byte_once;

#define vv_once_width() sizeof(vv_byte_once)
#define vv_once_init(slot) pthread_mutex_init(&(slot)->mutex, NULL)
#define vv_once_lock(slot) pthread_mutex_lock(&(slot)->mutex)
#define vv_once_address(slot) __atomic_load_n(&(slot)->address, __ATOMIC_ACQUIRE)
#define vv_once_size(slot) ((slot)->size)

static inline void vv_once_publish(vv_byte_once *slot, uint64_t address, uint64_t size) {
    slot->size = size;
    __atomic_store_n(&slot->address, address, __ATOMIC_RELEASE);
}

#ifdef __cplusplus
extern "C" {
#endif
static inline void vv_bytes_drop(uint64_t address, uint64_t size) {
    (void)size;
    free((void *)(uintptr_t)address);
}
static inline void vv_once_unlock(uint64_t handle) {
    pthread_mutex_unlock(&((vv_byte_once *)(uintptr_t)handle)->mutex);
}
static inline void vv_once_drop(uint64_t handle) {
    vv_byte_once *slot = (vv_byte_once *)(uintptr_t)handle;
    pthread_mutex_destroy(&slot->mutex);
    free((void *)(uintptr_t)slot->address);
}
#ifdef __cplusplus
}
#endif
