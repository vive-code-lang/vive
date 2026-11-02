/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_core.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>

bool vive_burst(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static uint64_t ids[2];
static unsigned count, resident, sends[2], receives[2];
static uintptr_t sent[2][2], received[2][2];

static unsigned index_for(uint64_t id) {
    for (unsigned i = 0; i < count; ++i) if (ids[i] == id) return i;
    assert(count < 2); ids[count] = id;
    return count++;
}

bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer message, uint64_t wait) {
    uintptr_t address = (uintptr_t)message.data;
    assert(__real_vv_owned_channel_send(id, message, wait));
    pthread_mutex_lock(&lock);
    unsigned i = index_for(id);
    assert(sends[i] < 2); sent[i][sends[i]++] = address;
    if (sends[i] == 1) {
        ++resident;
        pthread_cond_broadcast(&ready);
        while (resident < 2) pthread_cond_wait(&ready, &lock);
    }
    pthread_mutex_unlock(&lock);
    return true;
}

bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *message, uint64_t wait) {
    pthread_mutex_lock(&lock);
    while (resident < 2) pthread_cond_wait(&ready, &lock);
    unsigned i = index_for(id);
    pthread_mutex_unlock(&lock);
    assert(__real_vv_owned_channel_receive(id, message, wait));
    pthread_mutex_lock(&lock);
    assert(receives[i] < 2); received[i][receives[i]++] = (uintptr_t)message->data;
    pthread_mutex_unlock(&lock);
    return true;
}

static void *run(void *arg) {
    uint64_t value = *(const uint64_t *)arg, first, second;
    assert(vive_burst(value, ~value, &first, &second));
    assert(first == value && second == ~value);
    return NULL;
}

int main(void) {
    uint64_t inputs[] = {713, UINT64_MAX};
    pthread_t one, two;
    assert(!pthread_create(&one, NULL, run, &inputs[0]) && !pthread_create(&two, NULL, run, &inputs[1]));
    assert(!pthread_join(one, NULL) && !pthread_join(two, NULL));
    assert(count == 2 && ids[0] != ids[1] && resident == 2);
    for (unsigned i = 0; i < 2; ++i) {
        assert(sends[i] == 2 && receives[i] == 2);
        assert(sent[i][0] == received[i][0] && sent[i][1] == received[i][1]);
    }
    puts("two distinct channels simultaneously resident; four FIFO backings returned to their original instance");
}
