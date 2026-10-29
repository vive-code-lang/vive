/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static void *prepare_payload(void *, size_t);
static void release_payload(void *);
#define VV_REALLOC prepare_payload
#define VV_FREE release_payload
#include NET_SOURCE

static uintptr_t packets[4];
static bool released[4];
static unsigned allocated;
static uint64_t expected[2][2];
extern bool __real_vv_owned_channel_new(uint64_t *);
extern bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
extern bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
extern bool __real_vv_owned_channel_end_send(uint64_t);
extern bool __real_vv_owned_channel_end_receive(uint64_t);
extern int __real_pthread_cond_wait(pthread_cond_t *, pthread_mutex_t *);

typedef struct {
    uint64_t id, sent[2], received[2], blocked_word;
    unsigned sends, receives, receive_calls, sender_closed, receiver_closed;
    pthread_mutex_t *queue_lock;
    pthread_t sender;
} lane_observation;

static lane_observation lanes[2];
static unsigned opens;
static pthread_mutex_t log_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t event = PTHREAD_COND_INITIALIZER;
static _Thread_local int sending_lane = -1;
static _Thread_local uint64_t sending_word;

static void *prepare_payload(void *old, size_t bytes) {
    assert(!opens && !old && bytes == sizeof(uint64_t) && allocated < 4);
    void *data = malloc(bytes);
    assert(data);
    packets[allocated++] = (uintptr_t)data;
    return data;
}

static void release_payload(void *data) {
    if (!data) return;
    pthread_mutex_lock(&log_lock);
    unsigned i = 0;
    while (i < allocated && packets[i] != (uintptr_t)data) i++;
    assert(i < allocated && !released[i]);
    released[i] = true;
    pthread_mutex_unlock(&log_lock);
    free(data);
}

static int lane_of(uint64_t id) {
    assert(opens == 2);
    if (id == lanes[0].id) return 0;
    assert(id == lanes[1].id);
    return 1;
}

bool __wrap_vv_owned_channel_new(uint64_t *id) {
    assert(allocated == 4);
    if (!__real_vv_owned_channel_new(id)) return false;
    assert(opens < 2);
    lanes[opens++].id = *id;
    return true;
}

bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    int lane = lane_of(id);
    assert(data.len == 1 && wait == 1 && lanes[lane].sends < 2);
    assert((uintptr_t)data.data == packets[2 * lane + lanes[lane].sends]);
    sending_lane = lane;
    /* The recipient may free the transferred buffer as soon as the provider accepts it. */
    sending_word = ((uint64_t *)data.data)[0];
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    sending_lane = -1;
    if (ok) {
        pthread_mutex_lock(&log_lock);
        assert(lanes[lane].sends < 2);
        lanes[lane].sent[lanes[lane].sends++] = sending_word;
        pthread_mutex_unlock(&log_lock);
    }
    return ok;
}

bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *data, uint64_t wait) {
    int lane = lane_of(id);
    assert(wait == 1);
    pthread_mutex_lock(&log_lock);
    lanes[lane].receive_calls++;
    pthread_mutex_unlock(&log_lock);
    if (!__real_vv_owned_channel_receive(id, data, wait)) return false;
    assert(data->len == 1);
    pthread_mutex_lock(&log_lock);
    assert(lanes[lane].receives < 2);
    assert((uintptr_t)data->data == packets[2 * lane + lanes[lane].receives]);
    lanes[lane].received[lanes[lane].receives++] = ((uint64_t *)data->data)[0];
    pthread_mutex_unlock(&log_lock);
    return true;
}

static bool observe_close(uint64_t id, bool sending) {
    int lane = lane_of(id);
    bool closed = sending ? __real_vv_owned_channel_end_send(id)
                          : __real_vv_owned_channel_end_receive(id);
    if (closed) {
        pthread_mutex_lock(&log_lock);
        if (sending) lanes[lane].sender_closed++;
        else lanes[lane].receiver_closed++;
        pthread_mutex_unlock(&log_lock);
    }
    return closed;
}

bool __wrap_vv_owned_channel_end_send(uint64_t id) { return observe_close(id, true); }
bool __wrap_vv_owned_channel_end_receive(uint64_t id) { return observe_close(id, false); }

int __wrap_pthread_cond_wait(pthread_cond_t *cond, pthread_mutex_t *mutex) {
    if (CYCLE && sending_lane >= 0) {
        pthread_mutex_lock(&log_lock);
        lane_observation *l = &lanes[sending_lane];
        l->queue_lock = mutex;
        l->sender = pthread_self();
        l->blocked_word = sending_word;
        pthread_cond_signal(&event);
        pthread_mutex_unlock(&log_lock);
    }
    return __real_pthread_cond_wait(cond, mutex);
}

static void *observe_cycle(void *unused) {
    (void)unused;
    pthread_mutex_lock(&log_lock);
    while (!lanes[0].queue_lock || !lanes[1].queue_lock)
        __real_pthread_cond_wait(&event, &log_lock);
    pthread_mutex_t *first = lanes[0].queue_lock, *second = lanes[1].queue_lock;
    pthread_mutex_unlock(&log_lock);
    /* Both actual provider locks are released only as the workers enter their waits. */
    assert(first != second);
    pthread_mutex_lock(first);
    pthread_mutex_lock(second);
    assert(!pthread_equal(lanes[0].sender, lanes[1].sender));
    for (int i = 0; i < 2; i++) {
        assert(lanes[i].sends == 1 && lanes[i].receive_calls == 0 && lanes[i].receives == 0);
        assert(!lanes[i].sender_closed && !lanes[i].receiver_closed);
    }
    for (int i = 0; i < 2; i++)
        assert(lanes[i].sent[0] == expected[i][0] && lanes[i].blocked_word == expected[i][1]);
    for (unsigned i = 0; i < 4; i++) assert(!released[i]);
    printf("cycle full=%" PRIu64 ",%" PRIu64 " pending_sends=%" PRIu64 ",%" PRIu64
           " distinct_workers=2 real_wait_mutexes=2 receive_calls=0 open_ends=4 queued_payloads=2 unsent_payloads=2\n",
           lanes[0].sent[0], lanes[1].sent[0], lanes[0].blocked_word, lanes[1].blocked_word);
    fflush(stdout);
    _Exit(0);
}

int main(int argc, char **argv) {
    assert(argc == 5);
    uint64_t inputs[4];
    for (int i = 0; i < 4; i++) inputs[i] = strtoull(argv[i + 1], NULL, 10);
    expected[0][0] = inputs[0]; expected[0][1] = inputs[1];
    expected[1][0] = inputs[2] & 1; expected[1][1] = inputs[3] & 1;
    if (CYCLE) {
        pthread_t observer;
        assert(pthread_create(&observer, NULL, observe_cycle, NULL) == 0);
    }
    uint64_t a, b, c, d;
    assert(vive_net(inputs[0], inputs[1], inputs[2], inputs[3], &a, &b, &c, &d));
    assert(!CYCLE);
    assert(a == expected[1][0] && b == expected[1][1] && c == expected[0][0] && d == expected[0][1]);
    for (int i = 0; i < 2; i++) {
        assert(lanes[i].sends == 2 && lanes[i].receive_calls == 2 && lanes[i].receives == 2);
        assert(lanes[i].sender_closed == 1 && lanes[i].receiver_closed == 1);
        for (int j = 0; j < 2; j++) {
            assert(lanes[i].sent[j] == expected[i][j]);
            assert(lanes[i].received[j] == expected[i][j]);
        }
    }
    for (unsigned i = 0; i < 4; i++) assert(released[i]);
    printf("pipeline replies=%" PRIu64 ",%" PRIu64 " requests=%" PRIu64 ",%" PRIu64
           " sent=4 received=4 closed_ends=4 payloads_freed=4\n", a, b, c, d);
}
