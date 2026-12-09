// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "native_services.h"
#include <assert.h>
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

static uint64_t reads;
bool vv_test_read(void) {
    __atomic_fetch_add(&reads, 1, __ATOMIC_RELAXED);
    return true;
}

static vv_owned_OnceBytes table;
static void *read_slot(void *path) {
    uint64_t state;
    assert(vive_read_slot(vv_borrow_OnceBytes(&table), 1, (const uint8_t *)path, strlen((const char *)path) + 1, 3, &state));
    assert(state == 3);
    return NULL;
}

int main(void) {
    fesetround(FE_DOWNWARD);
    feraiseexcept(FE_INEXACT);
    assert(vive_run_fp(1));
    assert(fegetround() == FE_DOWNWARD);
    assert(fetestexcept(FE_ALL_EXCEPT) == FE_INEXACT);
    fesetenv(FE_DFL_ENV);

    assert(vive_check_pages());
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

    pthread_t threads[6];
    for (int i = 0; i < 6; ++i) assert(!pthread_create(&threads[i], NULL, read_slot, path));
    for (int i = 0; i < 6; ++i) assert(!pthread_join(threads[i], NULL));
    assert(reads == 4);
    unlink(path);
    assert(vive_read_path(vv_borrow_FileMapping(&mapped)));
    read_slot(path);

    mapped.drop(&mapped.value);
    table.drop(&table.value);
}
