/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Stages 1..4 refuse the corresponding payload and every later allocation.
   Stages 5/6 refuse a queue and stage 7 refuses pthread dispatch. */
static unsigned stage, attempted, granted, freed, opens, queues, dispatches;
static void *backing[4];
static uint64_t ids[2];
static unsigned senders, receivers;

static void *payload_realloc(void *previous, size_t size) {
    assert(!previous && size == sizeof(uint64_t));
    assert(++attempted <= 4);
    if (stage <= 4 && attempted >= stage) return NULL;
    void *data = malloc(size);
    assert(data);
    backing[granted++] = data;
    return data;
}

static void payload_free(void *data) {
    if (data) {
        assert(freed < granted && data == backing[granted - freed - 1]);
        freed++;
    }
    free(data);
}

#define VV_REALLOC payload_realloc
#define VV_FREE payload_free
#include NET_SOURCE

extern bool __real_vv_owned_channel_new(uint64_t *);
extern bool __real_vv_owned_channel_end_send(uint64_t);
extern bool __real_vv_owned_channel_end_receive(uint64_t);

bool __wrap_vv_owned_channel_new(uint64_t *id) {
    assert(++opens <= 2);
    if (stage == 4 + opens) return false;
    assert(__real_vv_owned_channel_new(id));
    ids[queues++] = *id;
    return true;
}

static unsigned queue_bit(uint64_t id) {
    if (queues >= 1 && id == ids[0]) return 1;
    assert(queues == 2 && id == ids[1]);
    return 2;
}

bool __wrap_vv_owned_channel_end_send(uint64_t id) {
    unsigned bit = queue_bit(id);
    assert(!(senders & bit) && __real_vv_owned_channel_end_send(id));
    senders |= bit;
    return true;
}

bool __wrap_vv_owned_channel_end_receive(uint64_t id) {
    unsigned bit = queue_bit(id);
    assert(!(receivers & bit) && __real_vv_owned_channel_end_receive(id));
    receivers |= bit;
    return true;
}

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*body)(void *), void *arg) {
    (void)thread; (void)attr; (void)body; (void)arg;
    assert(stage == 7 && ++dispatches == 1);
    return EAGAIN;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    stage = (unsigned)strtoul(argv[1], NULL, 10);
    assert(stage >= 1 && stage <= 7);
    uint64_t a = 91, b = 92, c = 93, d = 94;
    assert(!vive_net(11, 12, 1, 0, &a, &b, &c, &d));
    assert(a == 91 && b == 92 && c == 93 && d == 94);
    assert(granted == (stage <= 4 ? stage - 1 : 4) && freed == granted);
    assert(attempted == (stage <= 4 ? stage : 4));
    assert(queues == (stage <= 5 ? 0 : stage - 5));
    assert(opens == (stage <= 4 ? 0 : stage == 5 ? 1 : 2));
    assert(senders == (1u << queues) - 1 && receivers == senders);
    assert(dispatches == (stage == 7));
    printf("stage=%u attempts=%u freed=%u queues=%u closed_ends=%u dispatch_refusals=%u outputs=91,92,93,94\n",
           stage, attempted, freed, queues, 2 * queues, dispatches);
}
