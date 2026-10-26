/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "audit.h"
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

struct Queue {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    uint64_t item;
    bool tx_claimed, rx_claimed, tx_closed, rx_closed, saw_full, waited;
};
static struct Queue q;
static _Thread_local bool producer;

/* Only the host assigns a role, and each role can claim one endpoint. */
bool ht_claim_tx(uint64_t *out)
{
    pthread_mutex_lock(&q.lock);
    bool ok = producer && !q.tx_claimed;
    if (ok) { q.tx_claimed = true; *out = (uintptr_t)&q; }
    pthread_mutex_unlock(&q.lock);
    return ok;
}

bool ht_claim_rx(uint64_t *out)
{
    pthread_mutex_lock(&q.lock);
    bool ok = !producer && !q.rx_claimed;
    if (ok) { q.rx_claimed = true; *out = (uintptr_t)&q; }
    pthread_mutex_unlock(&q.lock);
    return ok;
}

bool ht_put(uint64_t handle, uint64_t frame, uint64_t wait)
{
    assert(handle == (uintptr_t)&q && producer && frame);
    pthread_mutex_lock(&q.lock);
    while (wait && q.item && !q.rx_closed) {
        q.waited = true;
        pthread_cond_broadcast(&q.changed);
        pthread_cond_wait(&q.changed, &q.lock);
    }
    bool ok = !q.item && !q.rx_closed;
    if (ok) q.item = frame;
    else if (q.item && !wait) q.saw_full = true;
    pthread_cond_broadcast(&q.changed);
    pthread_mutex_unlock(&q.lock);
    return ok;
}

bool ht_get(uint64_t handle, uint64_t *out)
{
    assert(handle == (uintptr_t)&q && !producer);
    pthread_mutex_lock(&q.lock);
    while (!q.item && !q.tx_closed)
        pthread_cond_wait(&q.changed, &q.lock);
    bool ok = q.item != 0;
    if (ok) { *out = q.item; q.item = 0; }
    pthread_cond_broadcast(&q.changed);
    pthread_mutex_unlock(&q.lock);
    return ok;
}

bool ht_close(uint64_t handle)
{
    assert(handle == (uintptr_t)&q && producer);
    pthread_mutex_lock(&q.lock);
    assert(!q.tx_closed);
    q.tx_closed = true;
    pthread_cond_broadcast(&q.changed);
    pthread_mutex_unlock(&q.lock);
    return true;
}

/* Closing the receiver returns a live picture, if any, before the allocation
   can be retired. A waiting sender wakes with its original picture. */
bool ht_cancel(uint64_t handle, uint64_t *out)
{
    assert(handle == (uintptr_t)&q && !producer);
    pthread_mutex_lock(&q.lock);
    assert(!q.rx_closed);
    q.rx_closed = true;
    bool occupied = q.item != 0;
    if (occupied) { *out = q.item; q.item = 0; }
    pthread_cond_broadcast(&q.changed);
    pthread_mutex_unlock(&q.lock);
    return occupied;
}

struct Worker { uint64_t mode, sent; bool ok; };

static void *produce(void *args)
{
    struct Worker *w = args;
    producer = true;
    w->ok = vive_producer(w->mode, &w->sent);
    return NULL;
}

static void checked_threads(unsigned mode)
{
    const uint64_t sentinel = UINT64_MAX;
    struct Worker w = {.mode = mode, .sent = sentinel};
    uint64_t received = sentinel;
    memset(&q, 0, sizeof q);
    assert(!pthread_mutex_init(&q.lock, NULL));
    assert(!pthread_cond_init(&q.changed, NULL));
    audit_reset(0);
    /* Closing before worker start is a distinct cancellation boundary. */
    if (mode == 2) {
        assert(vive_consumer(mode, &received) && !received);
    }
    pthread_t worker;
    assert(!pthread_create(&worker, NULL, produce, &w));
    if (mode != 2) {
        /* Enter the receiver after the sender waits on the full slot. */
        pthread_mutex_lock(&q.lock);
        while (!q.waited && !q.tx_closed) pthread_cond_wait(&q.changed, &q.lock);
        pthread_mutex_unlock(&q.lock);
        assert(vive_consumer(mode, &received));
    }
    assert(!pthread_join(worker, NULL));
    assert(q.tx_closed && q.rx_closed && !q.item);
    assert(q.saw_full == (mode != 2) && q.waited == (mode != 2));
    assert(audit_finished() == (mode == 2 ? 1 : 2));
    if (mode == 0) {
        assert(w.ok && w.sent == 2 && received == 250 && audit_cross_thread() == 2);
    } else if (mode == 1) {
        assert(w.ok && w.sent == 1 && received == 114 && audit_cross_thread() == 1);
    } else {
        assert(!w.ok && w.sent == sentinel && !received && !audit_cross_thread());
    }
    printf("thread mode=%u sent=%" PRIu64 " received=%" PRIu64 " retired=%u cross_thread=%u waiter_woken=%d\n",
           mode, w.sent, received, audit_finished(), audit_cross_thread(), q.waited);
    pthread_cond_destroy(&q.changed);
    pthread_mutex_destroy(&q.lock);
}

static void checked_sequential(void)
{
    for (unsigned mode = 0; mode < 3; mode++) for (unsigned fail = 0; fail <= 2; fail++) {
        const uint64_t sentinel = UINT64_MAX;
        uint64_t result = sentinel;
        audit_reset(fail);
        bool ok = vive_sequential(mode, &result);
        assert(ok == !fail && result == (ok ? (mode ? 136 : 250) : sentinel));
        assert(audit_finished() == (fail ? fail - 1 : 2) && !audit_cross_thread());
        if (!fail) {
            assert(audit_id(0) == (mode == 2 ? 18 : 7));
            assert(audit_id(1) == (mode == 2 ? 7 : 18));
        }
        printf("sequential mode=%u allocation_refusal=%u retired=%u\n", mode, fail, audit_finished());
    }
}

int main(void)
{
    checked_sequential();
    for (unsigned mode = 0; mode < 3; mode++) checked_threads(mode);
    return 0;
}
