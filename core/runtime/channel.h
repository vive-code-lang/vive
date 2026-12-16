#ifndef VIVE_NATIVE_CHANNEL_H
#define VIVE_NATIVE_CHANNEL_H

#include "runtime.h"
#include <pthread.h>
#if VIVE_OBSERVE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#endif

// One host-owned FIFO. The parked sender and receiver share its mutex.
static pthread_mutex_t vive_channel_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t vive_channel_changed = PTHREAD_COND_INITIALIZER;
static struct {
    bool tx, rx, full;
    uint64_t pending;
#if VIVE_OBSERVE
    // Conformance observations: receives are a prefix of successful sends.
    uint64_t *sent;
    size_t count, capacity, received;
#endif
} vive_queue;

struct vive_channel_observation {
    bool peer_closed, has_last;
    uint64_t last;
};
static _Thread_local struct vive_channel_observation vive_channel_local;

static void vv_rt_channel_init(bool tx, bool rx) {
    vive_queue.tx = tx;
    vive_queue.rx = rx;
}

#if VIVE_OBSERVE
static void vv_rt_channel_record(uint64_t value) {
    if (vive_queue.count == vive_queue.capacity) {
        if (vive_queue.capacity > SIZE_MAX / sizeof *vive_queue.sent / 2) _Exit(70);
        size_t capacity = vive_queue.capacity ? 2 * vive_queue.capacity : 8;
        uint64_t *sent = realloc(vive_queue.sent, capacity * sizeof *sent);
        if (!sent) _Exit(70);
        vive_queue.sent = sent;
        vive_queue.capacity = capacity;
    }
    vive_queue.sent[vive_queue.count++] = value;
}
#endif

static bool vv_rt_channel_send(bool blocking, uint64_t value) {
    pthread_mutex_lock(&vive_channel_lock);
    while (blocking && vv_rt_channel_io_ok && vive_queue.rx && vive_queue.full)
        pthread_cond_wait(&vive_channel_changed, &vive_channel_lock);
    bool ok = vive_queue.rx && vv_rt_channel_io_ok && !vive_queue.full;
    vive_channel_local.peer_closed = !vive_queue.rx;
    if (ok) {
#if VIVE_OBSERVE
        vv_rt_channel_record(value);
#endif
        vive_queue.pending = value;
        vive_queue.full = true;
        pthread_cond_broadcast(&vive_channel_changed);
    }
    pthread_mutex_unlock(&vive_channel_lock);
    return ok;
}

static bool vv_rt_channel_recv(bool blocking, uint64_t *out) {
    pthread_mutex_lock(&vive_channel_lock);
    while (blocking && vv_rt_channel_io_ok && vive_queue.tx && !vive_queue.full)
        pthread_cond_wait(&vive_channel_changed, &vive_channel_lock);
    bool ok = vv_rt_channel_io_ok && vive_queue.full;
    vive_channel_local.peer_closed = vv_rt_channel_io_ok && !vive_queue.full && !vive_queue.tx;
    if (ok) {
        vive_channel_local.has_last = true;
        vive_channel_local.last = vive_queue.pending;
        if (out) *out = vive_queue.pending;
#if VIVE_OBSERVE
        vive_queue.received++;
#endif
        vive_queue.full = false;
        pthread_cond_broadcast(&vive_channel_changed);
    }
    pthread_mutex_unlock(&vive_channel_lock);
    return ok;
}

static void vv_rt_channel_close(bool tx) {
    pthread_mutex_lock(&vive_channel_lock);
    if (tx) {
        vive_queue.tx = false;
    } else {
        vive_queue.rx = false;
        vive_queue.full = false;
    }
    vive_channel_local.peer_closed = false;
    pthread_cond_broadcast(&vive_channel_changed);
    pthread_mutex_unlock(&vive_channel_lock);
}

static bool vv_rt_channel_peer_closed(void) {
    return vive_channel_local.peer_closed;
}

static bool vv_rt_channel_matches(uint64_t word) {
    return vive_channel_local.has_last && vive_channel_local.last == word;
}

// Channel.runtime.join keeps the right local observation. In a call the
// right part is the suspended frame; in a fork it is the returning sibling.
static bool vv_rt_channel_call(vv_rt_procedure fn, struct vive_row *rows, uint64_t *words) {
    struct vive_channel_observation saved = vive_channel_local;
    bool ok = fn(rows, words);
    vive_channel_local = saved;
    return ok;
}

struct vive_channel_worker {
    vv_rt_procedure fn;
    struct vive_row *rows;
    uint64_t *words;
    struct vive_channel_observation observation;
    bool ok;
};

static void *vv_rt_channel_work(void *arg) {
    struct vive_channel_worker *w = arg;
    vive_channel_local = w->observation;
    w->ok = w->fn(w->rows, w->words);
    w->observation = vive_channel_local;
    return NULL;
}

static bool vv_rt_channel_fork(vv_rt_procedure left, vv_rt_procedure right,
                               struct vive_row *rows, uint64_t *words, size_t cut) {
    struct vive_channel_worker caller = {left, rows, words, vive_channel_local, false};
    struct vive_channel_worker sibling = {right, rows + cut, words + cut, vive_channel_local, false};
    vv_rt_parallel(vv_rt_channel_work, &caller, &sibling, true);
    vive_channel_local = sibling.observation;
    return caller.ok && sibling.ok;
}

#if VIVE_OBSERVE
static void vv_rt_channel_words(size_t start, size_t end) {
    putchar('[');
    for (size_t i = start; i < end; ++i) {
        if (i != start) putchar(',');
        printf("%" PRIu64, vive_queue.sent[i]);
    }
    putchar(']');
}

static void vv_rt_channel_report(void) {
    fputs(",\"channel\":{\"sent\":", stdout);
    vv_rt_channel_words(0, vive_queue.count);
    fputs(",\"received\":", stdout);
    vv_rt_channel_words(0, vive_queue.received);
    fputs(",\"discarded\":", stdout);
    vv_rt_channel_words(vive_queue.received, vive_queue.rx ? vive_queue.received : vive_queue.count);
    putchar('}');
    free(vive_queue.sent);
}
#endif

#endif
