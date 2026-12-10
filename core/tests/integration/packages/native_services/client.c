// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "native_services.h"
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

bool vv_test_fp(uint64_t mode) {
    assert(fegetround() == FE_TONEAREST);
    assert(!fetestexcept(FE_ALL_EXCEPT));
    fesetround(FE_UPWARD);
    feraiseexcept(FE_INVALID);
    if (mode) {
        assert(!vive_run_fp(0));
        assert(fegetround() == FE_UPWARD);
        assert(fetestexcept(FE_INVALID));
    }
    return mode;
}

bool vv_raise_mode(void) { return !fesetround(FE_UPWARD); }

bool vv_check_mode(uint64_t expected) {
    return fegetround() == (expected == 2 ? FE_DOWNWARD : expected ? FE_UPWARD : FE_TONEAREST);
}

static unsigned settled;
bool vv_settle(uint64_t value) {
    assert(value == 1);
    assert(fegetround() == (settled ? FE_UPWARD : FE_TONEAREST));
    feraiseexcept(FE_INVALID);
    ++settled;
    return false;
}

/* Nested cleanup must not deliver cancellation before the caller finishes. */
bool vv_retired(void) {
    int state;
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &state));
    assert(!pthread_setcancelstate(state, NULL));
    return state == PTHREAD_CANCEL_DISABLE;
}

static uint64_t reads;
bool vv_test_read(void) {
    __atomic_fetch_add(&reads, 1, __ATOMIC_RELAXED);
    return true;
}

static vv_owned_Mutex lock;
static uint64_t counter;
bool vv_test_increment(void) {
    ++counter;
    return true;
}

static vv_owned_OnceBytes table;
static void *read_slot(void *path) {
    uint64_t state;
    assert(vive_read_slot(vv_borrow_OnceBytes(&table), 1, (const uint8_t *)path, strlen((const char *)path) + 1, 3, &state));
    assert(state == 3);
    for (int i = 0; i < 300; ++i)
        assert(vive_locked_increment(vv_borrow_Mutex(&lock), i % 3) == (i % 3 != 0));
    return NULL;
}

int main(void) {
    fesetround(FE_DOWNWARD);
    feraiseexcept(FE_INEXACT);
    assert(vive_run_fp(1));
    assert(fegetround() == FE_DOWNWARD);
    assert(fetestexcept(FE_ALL_EXCEPT) == FE_INEXACT);
    assert(vive_check_scope(1));
    assert(fegetround() == FE_UPWARD);
    fesetround(FE_DOWNWARD);
    assert(vive_check_cleanup(1));
    assert(settled == 2 && fegetround() == FE_DOWNWARD);
    assert(fetestexcept(FE_INVALID | FE_INEXACT) == (FE_INVALID | FE_INEXACT));
    assert(vive_check_cleanup(0));
    assert(settled == 3 && fegetround() == FE_UPWARD);
    assert(!vv_retired());
    fesetenv(FE_DFL_ENV);

    assert(vive_check_pages());
    assert(vive_check_pins());
    char path[] = "host-data-XXXXXX";
    int fd = mkstemp(path);
    assert(fd >= 0 && write(fd, "payload", 7) == 7);
    close(fd);

    const uint8_t *name = (const uint8_t *)path;
    vv_owned_FileMapping mapped = {0};
    assert(vive_map_path(name, sizeof(path), &mapped));
    assert(vive_new_table(&table));
    uint64_t state;
    vv_read_OnceBytes borrow = vv_borrow_OnceBytes(&table);
    assert(vive_read_slot(borrow, 0, name, sizeof(path), 0, &state) && !state);
    assert(!vive_read_slot(borrow, 0, name, sizeof(path), 1, &state));
    assert(vive_read_slot(borrow, 0, name, sizeof(path), 2, &state) && state == 2);
    assert(vive_read_slot(borrow, 0, name, sizeof(path), 3, &state) && state == 2);

    vv_owned_Mutex heap = {0};
    assert(vive_new_mutex(&heap));
    assert(vive_locked_increment(vv_borrow_Mutex(&heap), 1));
    heap.drop(&heap.value);

    uint64_t size, alignment;
    pthread_mutex_t storage;
    assert(vive_mutex_layout(&size, &alignment));
    assert(size == sizeof(storage) && alignment == _Alignof(pthread_mutex_t));
    assert(vive_new_mutex_at((uintptr_t)&storage, &lock));
    const char *reason = strerror(EDEADLK);
    assert(vive_check_reason(EDEADLK, (const uint8_t *)reason, strlen(reason)));
    pthread_t threads[6];
    for (int i = 0; i < 6; ++i) assert(!pthread_create(&threads[i], NULL, read_slot, path));
    for (int i = 0; i < 6; ++i) assert(!pthread_join(threads[i], NULL));
    assert(reads == 4);
    unlink(path);
    assert(vive_read_path(vv_borrow_FileMapping(&mapped)));
    read_slot(path);

    assert(counter == 2101);
    lock.drop(&lock.value);
    mapped.drop(&mapped.value);
    table.drop(&table.value);
}
