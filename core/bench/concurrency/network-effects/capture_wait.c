/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "owned_channel.c"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_net(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
extern bool __real_vv_owned_channel_new(uint64_t *);
extern bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
extern bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
extern int __real_pthread_cond_wait(pthread_cond_t *, pthread_mutex_t *);

static bool expect_wait;
static uint64_t opened[3], first, outputs[4];
static unsigned opens, sends, receives;
static pthread_mutex_t observed = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static pthread_t workers[2];
static bool waiting[2];
static _Thread_local int lane = -1;

bool __wrap_vv_owned_channel_new(uint64_t *id) {
    bool ok = __real_vv_owned_channel_new(id);
    if (expect_wait && ok) {
        assert(opens < 3);
        opened[opens++] = *id;
    }
    return ok;
}

bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    if (expect_wait) {
        assert(opens == 3 && id == opened[1] && wait == 1);
        ++sends;
        lane = 1;
    }
    return __real_vv_owned_channel_send(id, data, wait);
}

bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    if (expect_wait) {
        assert(opens == 3 && id == opened[0] && wait == 1);
        ++receives;
        lane = 0;
    }
    return __real_vv_owned_channel_receive(id, data, wait);
}

int __wrap_pthread_cond_wait(pthread_cond_t *condition, pthread_mutex_t *mutex) {
    if (expect_wait) {
        assert(lane == 0 || lane == 1);
        buffer_channel *q = channel_from(opened[lane]);
        assert(condition == &q->changed && mutex == &q->lock);
        pthread_mutex_lock(&observed);
        workers[lane] = pthread_self();
        waiting[lane] = true;
        pthread_cond_signal(&changed);
        pthread_mutex_unlock(&observed);
    }
    return __real_pthread_cond_wait(condition, mutex);
}

static void *observe(void *unused) {
    (void)unused;
    pthread_mutex_lock(&observed);
    while (!waiting[0] || !waiting[1])
        __real_pthread_cond_wait(&changed, &observed);
    assert(!pthread_equal(workers[0], workers[1]));
    pthread_mutex_unlock(&observed);

    buffer_channel *spare = channel_from(opened[0]), *request = channel_from(opened[1]);
    pthread_mutex_lock(&spare->lock);
    pthread_mutex_lock(&request->lock);
    assert(spare->sender && spare->receiver && !spare->full);
    assert(request->sender && request->receiver && request->full);
    assert(sends == 2 && receives == 1 && request->message.data.len == 1);
    assert(*(uint64_t *)request->message.data.data == first);
    for (unsigned i = 0; i < 4; ++i) assert(outputs[i] == UINT64_MAX);
    printf("two workers waiting, spare empty, request full with %" PRIu64 "\n", first);
    fflush(stdout);
    _Exit(0);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    expect_wait = strcmp(argv[1], "wait") == 0;
    first = strtoull(argv[2], NULL, 10);
    for (unsigned i = 0; i < 4; ++i) outputs[i] = UINT64_MAX;
    if (expect_wait) {
        pthread_t observer;
        assert(!pthread_create(&observer, NULL, observe, NULL));
    }
    bool ok = vive_net(first, 91, 1, 0, outputs, outputs+1, outputs+2, outputs+3);
    assert(!expect_wait && ok);
    assert(outputs[0] == 1 && outputs[1] == 0 && outputs[2] == first && outputs[3] == 91);
    printf("returned 1, 0, %" PRIu64 ", 91\n", first);
    return 0;
}
