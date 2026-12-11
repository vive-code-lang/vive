/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_abi.h"
#include <stdlib.h>
#include <pthread.h>

/* Each open endpoint owns one reference. Its unique source owner excludes a
   concurrent close on that same endpoint. All state shared by the ends is locked. */
typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    bool sender, receiver, full;
    union {
        vv_buffer data;
        bool right;
    } message;
} buffer_channel;

static buffer_channel *channel_from(uint64_t id) {
    return (buffer_channel *)(uintptr_t)id;
}

bool vv_owned_channel_new(uint64_t *id) {
    buffer_channel *q = calloc(1, sizeof *q);
    if (!q) return false;
    if (pthread_mutex_init(&q->lock, NULL)) { free(q); return false; }
    if (pthread_cond_init(&q->changed, NULL)) {
        pthread_mutex_destroy(&q->lock);
        free(q);
        return false;
    }
    q->sender = q->receiver = true;
    *id = (uint64_t)(uintptr_t)q;
    return true;
}

/* On acceptance the endpoint owns the locked slot until publish_slot. */
static bool begin_send(buffer_channel *q, uint64_t wait) {
    pthread_mutex_lock(&q->lock);
    while (wait && q->full && q->receiver)
        pthread_cond_wait(&q->changed, &q->lock);
    if (q->receiver && !q->full) return true;
    pthread_mutex_unlock(&q->lock);
    return false;
}

static bool begin_receive(buffer_channel *q, uint64_t wait) {
    pthread_mutex_lock(&q->lock);
    while (wait && !q->full && q->sender)
        pthread_cond_wait(&q->changed, &q->lock);
    if (q->full) return true;
    pthread_mutex_unlock(&q->lock);
    return false;
}

static void publish_slot(buffer_channel *q, bool full) {
    q->full = full;
    pthread_cond_signal(&q->changed);
    pthread_mutex_unlock(&q->lock);
}

bool vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    if (!begin_send(q, wait)) return false;
    q->message.data = data;
    publish_slot(q, true);
    return true;
}

bool vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    if (!begin_receive(q, wait)) return false;
    *data = q->message.data;
    q->message.data = (vv_buffer){0};
    publish_slot(q, false);
    return true;
}

/* The sealed source endpoints agree on the slot member at every step. */
bool vv_owned_channel_select(uint64_t id, uint64_t right, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    if (!begin_send(q, wait)) return false;
    q->message.right = right != 0;
    publish_slot(q, true);
    return true;
}

bool vv_owned_channel_offer(uint64_t id, uint64_t *right, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    if (!begin_receive(q, wait)) return false;
    *right = q->message.right;
    publish_slot(q, false);
    return true;
}

static bool end_channel(uint64_t id, bool sending) {
    buffer_channel *q = channel_from(id);
    pthread_mutex_lock(&q->lock);
    if (!sending && q->full) {
        pthread_mutex_unlock(&q->lock);
        return false;
    }
    if (sending) q->sender = false;
    else q->receiver = false;
    bool last = !q->sender && !q->receiver;
    pthread_cond_signal(&q->changed);
    pthread_mutex_unlock(&q->lock);
    if (last) {
        pthread_cond_destroy(&q->changed);
        pthread_mutex_destroy(&q->lock);
        free(q);
    }
    return true;
}

bool vv_owned_channel_end_send(uint64_t id) { return end_channel(id, true); }
bool vv_owned_channel_end_receive(uint64_t id) { return end_channel(id, false); }
