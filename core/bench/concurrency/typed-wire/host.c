/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "cursor.h"
#include "vive_core.h"
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>

bool vive_typed_wire(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_typed_wire_closed(uint64_t, uint64_t *);

static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static struct allocation { uintptr_t addr; size_t bytes; bool live; } allocations[2];
static struct attempt { uintptr_t addr; size_t bytes; } attempts[3], receipts[2];
static unsigned allocated, freed, tries, takes, refused, opened, closed, reads, eofs, crossing;
static unsigned total_roots, total_closed, total_reads, total_eofs, total_crossing, total_refused;
static bool force_full, deny_body;
static uint64_t channel, cursor, expected;
static pthread_t creator;

static void reset(bool force, bool deny) {
    assert(allocated == freed && opened == closed && rf_cursor_live_for_test() == 0);
    total_closed += closed;
    total_reads += reads;
    total_eofs += eofs;
    total_crossing += crossing;
    total_refused += refused;
    allocated = freed = tries = takes = refused = opened = closed = reads = eofs = crossing = 0;
    channel = cursor = 0;
    force_full = force;
    deny_body = deny;
}

void *audit_realloc(void *old, size_t bytes) {
    assert(!old && (bytes == 8 || bytes == 16));
    if (deny_body && bytes == 16) return NULL;
    pthread_mutex_lock(&mutex);
    void *p = realloc(NULL, bytes);
    assert(p && allocated < 2);
    allocations[allocated++] = (struct allocation){(uintptr_t)p, bytes, true};
    pthread_mutex_unlock(&mutex);
    return p;
}

static struct allocation *live_allocation(void *p) {
    for (unsigned i = 0; i < allocated; ++i)
        if (allocations[i].live && allocations[i].addr == (uintptr_t)p) return &allocations[i];
    assert(0 && "backing is not live");
    return NULL;
}

void audit_free(void *p) {
    if (!p) return;
    pthread_mutex_lock(&mutex);
    live_allocation(p)->live = false;
    ++freed;
    free(p);
    pthread_mutex_unlock(&mutex);
}

static void bind_channel(uint64_t id) {
    if (!channel) channel = id;
    assert(id && channel == id);
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    pthread_mutex_lock(&mutex);
    bind_channel(id);
    assert(tries < 3 && data.len == 1 && data.cap == 1);
    attempts[tries++] = (struct attempt){(uintptr_t)data.data, live_allocation(data.data)->bytes};
    pthread_mutex_unlock(&mutex);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    if (!ok) {
        pthread_mutex_lock(&mutex);
        ++refused;
        pthread_cond_broadcast(&changed);
        pthread_mutex_unlock(&mutex);
    }
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *out, uint64_t wait) {
    pthread_mutex_lock(&mutex);
    bind_channel(id);
    while (force_full && !refused) pthread_cond_wait(&changed, &mutex);
    pthread_mutex_unlock(&mutex);
    bool ok = __real_vv_owned_channel_receive(id, out, wait);
    if (ok) {
        pthread_mutex_lock(&mutex);
        assert(takes < 2 && out->len == 1 && out->cap == 1);
        receipts[takes++] = (struct attempt){(uintptr_t)out->data, live_allocation(out->data)->bytes};
        pthread_mutex_unlock(&mutex);
    }
    return ok;
}

bool __real_rf_cursor_open(uint64_t, uint64_t, uint64_t *);
bool __wrap_rf_cursor_open(uint64_t start, uint64_t count, uint64_t *out) {
    pthread_mutex_lock(&mutex);
    assert(!opened && count == 1 && __real_rf_cursor_open(start, count, out));
    cursor = *out;
    expected = start;
    creator = pthread_self();
    ++opened;
    assert(rf_cursor_live_for_test() == 1);
    pthread_mutex_unlock(&mutex);
    return true;
}

bool __real_rf_cursor_next(uint64_t, uint64_t *);
bool __wrap_rf_cursor_next(uint64_t handle, uint64_t *out) {
    pthread_mutex_lock(&mutex);
    assert(handle == cursor && opened && !closed);
    *out = 93;
    bool ok = __real_rf_cursor_next(handle, out);
    if (ok) { assert(!reads && *out == expected); ++reads; }
    else { assert(reads == 1 && *out == 93); ++eofs; }
    pthread_mutex_unlock(&mutex);
    return ok;
}

bool __real_rf_cursor_close(uint64_t);
bool __wrap_rf_cursor_close(uint64_t handle) {
    pthread_mutex_lock(&mutex);
    assert(handle == cursor && !closed && reads == 1 && eofs == 1 && __real_rf_cursor_close(handle));
    crossing += !pthread_equal(creator, pthread_self());
    ++closed;
    assert(rf_cursor_live_for_test() == 0);
    pthread_mutex_unlock(&mutex);
    return true;
}

int main(void) {
    const uint64_t seeds[] = {0, 713, UINT64_MAX};
    for (unsigned i = 0; i < sizeof seeds / sizeof *seeds; ++i) {
        uint64_t a = seeds[i], b = ~a, x = 93, y = 94;
        reset(true, false);
        assert(vive_typed_wire(a, b, &x, &y) && x == a && y == (b ^ 713));
        ++total_roots;
        assert(tries == 3 && takes == 2 && refused == 1 && crossing == 1);
        assert(attempts[0].bytes == 8 && attempts[1].bytes == 16 && attempts[2].bytes == 16);
        assert(attempts[1].addr == attempts[2].addr && attempts[0].addr != attempts[1].addr);
        assert(receipts[0].addr == attempts[0].addr && receipts[1].addr == attempts[2].addr);
        assert(receipts[0].bytes == 8 && receipts[1].bytes == 16);
        reset(false, false);
        assert(vive_typed_wire_closed(a, &x) && x == (a ^ 713));
        ++total_roots;
        assert(tries == 2 && takes == 1 && refused == 1 && !crossing && closed == 1);
        assert(attempts[0].bytes == 8 && attempts[1].bytes == 16 && receipts[0].addr == attempts[0].addr);
        reset(false, true);
        x = 93;
        y = 94;
        assert(!vive_typed_wire(a, b, &x, &y) && x == 93 && y == 94);
        ++total_roots;
        assert(tries == 1 && takes == 1 && !refused && !opened);
    }
    reset(false, false);
    printf("%u roots, %u queue refusals, %u Rust cursor closes, %u cross-worker, %u reads, %u EOF, %" PRIu64 " live\n",
        total_roots, total_refused, total_closed, total_crossing, total_reads, total_eofs, rf_cursor_live_for_test());
}
