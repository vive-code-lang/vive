/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "cursor.h"
#include "vive_core.h"
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>

bool vive_mixed(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_closed_cursor(uint64_t, uint64_t *);

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static struct {
    uint64_t handle, next, remaining;
    pthread_t creator;
    bool live;
} cursors[2];
static unsigned opened, closed, reads, eofs, crossed, peak, refused, sent, taken;
static unsigned allocations, frees, starts, joins;
static unsigned total_closed, total_reads, total_eofs, total_crossed;
static uintptr_t last_attempt, last_sent, last_taken, last_freed;
static bool deny_start;

static void reset(void) {
    assert(opened == closed && sent == taken && starts == joins && allocations == frees);
    assert(rf_cursor_live_for_test() == 0);
    total_closed += closed;
    total_reads += reads;
    total_eofs += eofs;
    total_crossed += crossed;
    opened = closed = reads = eofs = crossed = peak = refused = sent = taken = 0;
    allocations = frees = starts = joins = 0;
    last_attempt = last_sent = last_taken = last_freed = 0;
    deny_start = false;
}

void *audit_realloc(void *old, size_t bytes) {
    assert(!old);
    void *p = realloc(old, bytes);
    assert(p);
    pthread_mutex_lock(&lock);
    ++allocations;
    pthread_mutex_unlock(&lock);
    return p;
}

void audit_free(void *p) {
    if (!p) return;
    pthread_mutex_lock(&lock);
    ++frees;
    last_freed = (uintptr_t)p;
    free(p);
    pthread_mutex_unlock(&lock);
}

bool __real_rf_cursor_open(uint64_t, uint64_t, uint64_t *);
bool __wrap_rf_cursor_open(uint64_t start, uint64_t count, uint64_t *out) {
    pthread_mutex_lock(&lock);
    assert(opened < 2 && __real_rf_cursor_open(start, count, out) && *out);
    for (unsigned i = 0; i < opened; ++i) assert(!cursors[i].live || cursors[i].handle != *out);
    cursors[opened].handle = *out;
    cursors[opened].next = start;
    cursors[opened].remaining = count;
    cursors[opened].creator = pthread_self();
    cursors[opened++].live = true;
    unsigned live = opened - closed;
    assert(rf_cursor_live_for_test() == live);
    if (peak < live) peak = live;
    pthread_mutex_unlock(&lock);
    return true;
}

static unsigned live_cursor(uint64_t handle) {
    for (unsigned i = 0; i < opened; ++i)
        if (cursors[i].live && cursors[i].handle == handle) return i;
    assert(0 && "unknown or already closed Rust cursor");
    return 0;
}

bool __real_rf_cursor_next(uint64_t, uint64_t *);
bool __wrap_rf_cursor_next(uint64_t handle, uint64_t *out) {
    pthread_mutex_lock(&lock);
    unsigned i = live_cursor(handle);
    const uint64_t sentinel = UINT64_C(0x5a5a1234fedc9876);
    *out = sentinel;
    bool ok = __real_rf_cursor_next(handle, out);
    assert(ok == (cursors[i].remaining != 0));
    if (ok) {
        assert(*out == cursors[i].next++);
        --cursors[i].remaining;
        ++reads;
    } else {
        assert(*out == sentinel);
        ++eofs;
    }
    assert(rf_cursor_live_for_test() == opened - closed);
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_rf_cursor_close(uint64_t);
bool __wrap_rf_cursor_close(uint64_t handle) {
    pthread_mutex_lock(&lock);
    unsigned i = live_cursor(handle);
    assert(!cursors[i].remaining && __real_rf_cursor_close(handle));
    crossed += !pthread_equal(cursors[i].creator, pthread_self());
    cursors[i].live = false;
    ++closed;
    assert(rf_cursor_live_for_test() == opened - closed);
    pthread_mutex_unlock(&lock);
    return true;
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    uintptr_t backing = (uintptr_t)data.data;
    assert(backing);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    pthread_mutex_lock(&lock);
    last_attempt = backing;
    if (ok) { ++sent; last_sent = backing; }
    else ++refused;
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *out, uint64_t wait) {
    bool ok = __real_vv_owned_channel_receive(id, out, wait);
    if (ok) {
        pthread_mutex_lock(&lock);
        ++taken;
        last_taken = (uintptr_t)out->data;
        pthread_mutex_unlock(&lock);
    }
    return ok;
}

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *id, const pthread_attr_t *attr, void *(*work)(void *), void *arg) {
    if (deny_start) return EAGAIN;
    int rc = __real_pthread_create(id, attr, work, arg);
    if (!rc) ++starts;
    return rc;
}

int __real_pthread_join(pthread_t, void **);
int __wrap_pthread_join(pthread_t id, void **result) {
    int rc = __real_pthread_join(id, result);
    if (!rc) ++joins;
    return rc;
}

int main(void) {
    const uint64_t seeds[] = { UINT64_MAX - 1, 0, 713 };
    unsigned roots = 0;
    for (unsigned i = 0; i < sizeof seeds / sizeof *seeds; ++i) {
        uint64_t a = seeds[i], b = ~a, result = 93;
        reset();
        assert(vive_mixed(0, a, b, &result) && result == (a ^ b));
        ++roots;
        assert(!opened && starts == 1 && sent == 2);
        reset();
        assert(vive_mixed(1, a, b, &result));
        ++roots;
        assert(result == (a ^ (a+1) ^ (a+2) ^ (a+3) ^ b ^ (b+1) ^ (b+2)));
        assert(peak == 2 && crossed == 2 && reads == 7 && eofs == 4 && closed == 2);
        assert(sent == 1 && last_sent == last_taken && last_taken == last_freed);
        reset();
        deny_start = true;
        result = 93;
        assert(!vive_mixed(1, a, b, &result) && result == 93);
        ++roots;
        assert(peak == 2 && !crossed && reads == 7 && eofs == 4 && closed == 2);
        assert(!starts && !sent);
        reset();
        assert(vive_closed_cursor(a, &result) && result == 0);
        ++roots;
        assert(closed == 1 && eofs == 2 && !reads && !crossed && refused == 1);
        assert(!sent && !starts && last_attempt && last_attempt == last_freed);
    }
    reset();
    printf("%u roots, %u Rust Box owners closed once, %u on the receiving worker, "
           "%u words, %u EOF sentinel checks, %" PRIu64 " live\n",
           roots, total_closed, total_crossed, total_reads, total_eofs, rf_cursor_live_for_test());
}
