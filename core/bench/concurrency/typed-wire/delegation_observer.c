/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *audit_realloc(void *, size_t);
static void audit_free(void *);
#define VV_REALLOC audit_realloc
#define VV_FREE audit_free
#include DELEGATE_SOURCE

enum { NORMAL, DATA_ALLOC, GRANT_ALLOC, DATA_OPEN, COURIER_OPEN, DISPATCH, GRANT_SEND, DATA_SEND };
static const unsigned expected_allocations[] = {2, 0, 1, 2, 2, 2, 2, 2};
static const unsigned expected_queues[] = {2, 0, 0, 0, 1, 2, 2, 2};
struct backing { uintptr_t address; bool released; };
struct lane { uint64_t id; unsigned sends, receives, closed_tx, closed_rx; };
struct observations {
    unsigned attempts, allocated, freed, tries, opened, dispatched;
    struct backing blocks[2];
    struct lane queues[2];
};
static struct observations trace;
static unsigned stage;
static uint64_t seed;
enum worker { UNASSIGNED, SENDER, RECEIVER };
static _Thread_local enum worker worker_role;
static pthread_mutex_t allocations = PTHREAD_MUTEX_INITIALIZER;

static void *audit_realloc(void *old, size_t size) {
    assert(!old && size == sizeof(uint64_t));
    ++trace.attempts;
    if (trace.attempts == stage && (stage == DATA_ALLOC || stage == GRANT_ALLOC)) return NULL;
    void *p = malloc(size);
    assert(p && trace.allocated < 2);
    trace.blocks[trace.allocated++].address = (uintptr_t)p;
    return p;
}

static void audit_free(void *p) {
    if (!p) return;
    pthread_mutex_lock(&allocations);
    unsigned n = trace.blocks[0].address == (uintptr_t)p ? 0 : 1;
    assert(n < trace.allocated && trace.blocks[n].address == (uintptr_t)p && !trace.blocks[n].released);
    trace.blocks[n].released = true;
    ++trace.freed;
    free(p);
    pthread_mutex_unlock(&allocations);
}

extern bool __real_vv_owned_channel_new(uint64_t *);
extern bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
extern bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
extern bool __real_vv_owned_channel_end_send(uint64_t);
extern bool __real_vv_owned_channel_end_receive(uint64_t);
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);

static void use_worker(enum worker role) {
    if (worker_role == UNASSIGNED) worker_role = role;
    assert(worker_role == role);
}

static unsigned which(uint64_t id) {
    if (id == trace.queues[0].id) return 0;
    assert(trace.opened == 2 && id == trace.queues[1].id);
    return 1;
}

bool __wrap_vv_owned_channel_new(uint64_t *id) {
    ++trace.tries;
    if ((stage == DATA_OPEN && trace.tries == 1) || (stage == COURIER_OPEN && trace.tries == 2)) return false;
    bool ok = __real_vv_owned_channel_new(id);
    assert(ok && *id && trace.opened < 2);
    trace.queues[trace.opened++].id = *id;
    return true;
}

int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *attrs, void *(*run)(void *), void *p) {
    ++trace.dispatched;
    return stage == DISPATCH ? EAGAIN : __real_pthread_create(t, attrs, run, p);
}

static void observe_buffer(unsigned channel, vv_buffer data) {
    assert((uintptr_t)data.data == trace.blocks[channel].address && data.len == 1);
    uint64_t value;
    memcpy(&value, data.data, sizeof value);
    assert(value == (channel == 0 ? seed : trace.queues[0].id));
}

bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    unsigned lane = which(id);
    use_worker(SENDER);
    ++trace.queues[lane].sends;
    assert(wait && trace.queues[lane].sends == 1);
    observe_buffer(lane, data);
    if ((stage == GRANT_SEND && lane == 1) || (stage == DATA_SEND && lane == 0)) return false;
    return __real_vv_owned_channel_send(id, data, wait);
}

bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    unsigned lane = which(id);
    use_worker(RECEIVER);
    ++trace.queues[lane].receives;
    assert(wait && trace.queues[lane].receives == 1);
    bool ok = __real_vv_owned_channel_receive(id, data, wait);
    if (ok) observe_buffer(lane, *data);
    return ok;
}

bool __wrap_vv_owned_channel_end_send(uint64_t id) {
    unsigned n = which(id);
    bool ok = __real_vv_owned_channel_end_send(id);
    if (ok) ++trace.queues[n].closed_tx;
    return ok;
}

bool __wrap_vv_owned_channel_end_receive(uint64_t id) {
    unsigned n = which(id);
    bool ok = __real_vv_owned_channel_end_receive(id);
    if (ok) ++trace.queues[n].closed_rx;
    return ok;
}

static void run(unsigned phase, uint64_t word) {
    trace = (struct observations){0};
    worker_role = UNASSIGNED;
    stage = phase;
    seed = word;
    uint64_t out = UINT64_C(0xc0de23);
    bool ok = vive_delegate(seed, &out);
    assert(ok == (stage == NORMAL) && out == (ok ? seed : UINT64_C(0xc0de23)));
    assert(trace.allocated == trace.freed && trace.allocated == expected_allocations[stage]);
    assert(trace.opened == expected_queues[stage]);
    for (unsigned n = 0; n < trace.opened; ++n)
        assert(trace.queues[n].closed_tx == 1 && trace.queues[n].closed_rx == 1);
    assert(trace.dispatched == (stage == NORMAL || stage >= DISPATCH));
    const struct lane data = trace.queues[0], grant = trace.queues[1];
    if (stage == NORMAL || stage == DATA_SEND) {
        assert(data.sends == 1 && grant.sends == 1 && data.receives == 1 && grant.receives == 1);
    } else if (stage == GRANT_SEND) {
        assert(!data.sends && !data.receives && grant.sends == 1 && grant.receives == 1);
    }
    printf("stage=%u seed=%" PRIu64 " ok=%d out=%" PRIu64
           " alloc/free=%u/%u opens=%u ends=%u dispatch=%u sends=%u/%u receives=%u/%u\n",
           stage, seed, ok, out, trace.allocated, trace.freed, trace.opened, 2 * trace.opened, trace.dispatched,
           data.sends, grant.sends, data.receives, grant.receives);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    unsigned phase = (unsigned)strtoul(argv[1], NULL, 10);
    uint64_t word = strtoull(argv[2], NULL, 10);
    assert(phase <= DATA_SEND);
    run(phase, word);
    if (phase != NORMAL) run(NORMAL, word);
}
