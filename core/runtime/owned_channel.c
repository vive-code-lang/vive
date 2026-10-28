/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "values.h"
#include <pthread.h>

/* Each open endpoint owns one reference. Its unique source owner excludes a
   concurrent close on that same endpoint. All state shared by the ends is locked. */
typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    bool sender, receiver, full;
    vv_buffer message;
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

bool vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    pthread_mutex_lock(&q->lock);
    while (wait && q->full && q->receiver)
        pthread_cond_wait(&q->changed, &q->lock);
    bool accepted = q->receiver && !q->full;
    if (accepted) {
        q->message = data;
        q->full = true;
        pthread_cond_signal(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return accepted;
}

bool vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    buffer_channel *q = channel_from(id);
    pthread_mutex_lock(&q->lock);
    while (wait && !q->full && q->sender)
        pthread_cond_wait(&q->changed, &q->lock);
    bool accepted = q->full;
    if (accepted) {
        *data = q->message;
        q->message = (vv_buffer){0};
        q->full = false;
        pthread_cond_signal(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return accepted;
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
