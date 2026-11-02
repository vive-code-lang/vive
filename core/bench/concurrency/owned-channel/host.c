/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_core.h"
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>

bool vive_probe(uint64_t, uint64_t *, uint64_t *);
bool vive_receiver_gone(uint64_t, uint64_t *);
#ifndef CHANNEL_STOCK
bool vive_exchange(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_outcomes(uint64_t, uint64_t, uint64_t *);
bool vive_burst(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_nested(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_protocol(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif

static pthread_mutex_t audit_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static unsigned attempts, live, sends, accepted, reads, refusals, launches, starts, joins;
static int deny_alloc, deny_launch, force_full;
static void *allocations[8];
static uintptr_t attempted[8], sent[8], received[8], freed[8];
static unsigned releases;

void *audit_realloc(void *old, size_t size) {
    assert(!old && size == sizeof(uint64_t));
    pthread_mutex_lock(&audit_lock);
    void *p = (int)++attempts == deny_alloc ? NULL : realloc(old, size);
    if (p) { assert(live < 8); allocations[live++] = p; }
    pthread_mutex_unlock(&audit_lock);
    return p;
}

void audit_free(void *p) {
    if (!p) return;
    pthread_mutex_lock(&audit_lock);
    unsigned i = 0;
    while (i < live && allocations[i] != p) ++i;
    assert(i < live);
    allocations[i] = allocations[--live];
    assert(releases < 8); freed[releases++] = (uintptr_t)p;
    pthread_mutex_unlock(&audit_lock);
    free(p);
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    pthread_mutex_lock(&audit_lock);
    uintptr_t backing = (uintptr_t)data.data;
    assert(sends < 8); attempted[sends++] = backing;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&audit_lock);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    pthread_mutex_lock(&audit_lock);
    if (ok) { assert(accepted < 8); sent[accepted++] = backing; }
    else { ++refusals; pthread_cond_broadcast(&changed); }
    pthread_mutex_unlock(&audit_lock);
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    pthread_mutex_lock(&audit_lock);
    while ((force_full == 1 && sends < 2) || (force_full == 2 && !refusals))
        pthread_cond_wait(&changed, &audit_lock);
    pthread_mutex_unlock(&audit_lock);
    bool ok = __real_vv_owned_channel_receive(id, data, wait);
    if (ok) {
        pthread_mutex_lock(&audit_lock);
        assert(reads < 8); received[reads++] = (uintptr_t)data->data;
        pthread_mutex_unlock(&audit_lock);
    }
    return ok;
}

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*fn)(void *), void *arg) {
    pthread_mutex_lock(&audit_lock);
    bool denied = (int)++launches == deny_launch;
    pthread_mutex_unlock(&audit_lock);
    if (denied) return EAGAIN;
    int status = __real_pthread_create(t, a, fn, arg);
    pthread_mutex_lock(&audit_lock);
    if (!status) ++starts;
    pthread_mutex_unlock(&audit_lock);
    return status;
}
int __real_pthread_join(pthread_t, void **);
int __wrap_pthread_join(pthread_t t, void **out) {
    int status = __real_pthread_join(t, out);
    pthread_mutex_lock(&audit_lock);
    if (!status) ++joins;
    pthread_mutex_unlock(&audit_lock);
    return status;
}

static void reset(int alloc, int launch, int full) {
    assert(!live && starts == joins && accepted == reads);
    for (unsigned i = 0; i < reads; ++i) assert(sent[i] == received[i]);
    attempts = sends = accepted = reads = refusals = launches = starts = joins = releases = 0;
    deny_alloc = alloc; deny_launch = launch; force_full = full;
}

int main(void) {
    unsigned cases = 0;
    const uint64_t seeds[] = {0, 713, UINT64_MAX};
    for (unsigned i = 0; i < 3; ++i) {
        uint64_t seed = seeds[i], x, y;
        for (int denied = 0; denied <= 2; ++denied) {
            reset(denied, 0, 0); x = 93; y = 94;
            bool ok = vive_probe(seed, &x, &y);
            assert(ok == !denied);
            assert(x == (ok ? seed : 93) && y == (ok ? seed + 1 : 94));
            assert(sends == (ok ? 2u : 0u) && accepted == (ok ? 1u : 0u));
            if (ok) assert(releases == 2 && freed[0] == attempted[0] && freed[1] == attempted[1]);
            ++cases;
        }
        reset(0, 0, 0);
        assert(vive_receiver_gone(seed, &x) && x == seed && sends == 1 && !accepted);
        assert(releases == 1 && freed[0] == attempted[0]);
        ++cases;
#ifndef CHANNEL_STOCK
        for (int launch = 0; launch <= 1; ++launch) {
            for (uint64_t l = 0; l <= 1; ++l) for (uint64_t r = 0; r <= 1; ++r) {
                reset(0, launch, 0);
                assert(vive_outcomes(l, r, &x));
                assert(x == (launch ? 4 : 2 * !l + !r));
                assert(starts == (unsigned)!launch && joins == starts);
                ++cases;
                reset(0, launch, 0);
                assert(vive_exchange(seed, l, r, &x, &y));
                assert(x == (launch ? 4 : l ? 0 : r ? 2 : 3) && y == seed);
                assert(starts == (unsigned)!launch && joins == starts);
                assert(accepted == (unsigned)(!launch && !l));
                ++cases;
            }
        }
        for (int refusal = 0; refusal <= 2; ++refusal) {
            for (uint64_t l = 0; l <= 1; ++l) for (uint64_t r = 0; r <= 1; ++r) {
                reset(0, refusal, 0);
                assert(vive_nested(l, r, seed, &x));
                assert(x == (refusal == 1 ? 5u : refusal == 2 ? 4u : 2u * !l + !r));
                assert(starts == (unsigned)(refusal == 0 ? 2 : refusal - 1) && joins == starts);
                ++cases;
            }
        }
        for (int denied = 0; denied <= 2; ++denied) {
            reset(denied, 0, !denied); x = 93; y = 94;
            bool ok = vive_burst(seed, ~seed, &x, &y);
            assert(ok == !denied && starts == 1 && joins == 1);
            assert(x == (ok ? seed : 93) && y == (ok ? ~seed : 94));
            assert(accepted == (denied ? (unsigned)(denied - 1) : 2u));
            ++cases;
            reset(denied, 0, denied ? 0 : 2); x = 93; y = 94;
            ok = vive_protocol(seed, ~seed, &x, &y);
            assert(ok == !denied && starts == 1 && joins == 1);
            assert(x == (ok ? seed : 93) && y == (ok ? ~seed : 94));
            assert(accepted == (denied ? (unsigned)(denied - 1) : 2u));
            if (ok) assert(sends == 3 && refusals == 1 && attempted[1] == attempted[2]);
            ++cases;
        }
#endif
    }
    reset(0,0,0);
    printf("%u checked calls, no live backing allocations or unjoined workers\n", cases);
}
