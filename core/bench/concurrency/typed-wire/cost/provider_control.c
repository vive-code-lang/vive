/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_core.h"
#include <pthread.h>

extern bool vv_owned_channel_new(uint64_t *);
extern bool vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
extern bool vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
extern bool vv_owned_channel_end_send(uint64_t);
extern bool vv_owned_channel_end_receive(uint64_t);

static void end_sender(uint64_t q) {
    while (!vv_owned_channel_end_send(q)) { }
}
static void end_receiver(uint64_t q) {
    while (!vv_owned_channel_end_receive(q)) { }
}
static uint64_t pop(vv_buffer *batch) {
    return ((uint64_t *)batch->data)[--batch->len];
}
static void discard_grants(vv_buffer *grant) {
    while (grant->len) end_receiver(pop(grant));
    vv_buffer_free(grant);
}

struct transfer {
    uint64_t data, courier;
    vv_buffer grant, words;
    bool sent;
};

static void *produce(void *arg) {
    struct transfer *t = arg;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();
    if (!vv_owned_channel_send(t->courier, t->grant, 1)) {
        end_sender(t->courier);
        discard_grants(&t->grant);
    } else {
        end_sender(t->courier);
        t->sent = vv_owned_channel_send(t->data, t->words, 1);
    }
    if (!t->sent) vv_buffer_free(&t->words);
    end_sender(t->data);
    return NULL;
}

static bool consume(uint64_t courier, uint64_t *value) {
    vv_buffer grant;
    bool delivered = vv_owned_channel_receive(courier, &grant, 1);
    end_receiver(courier);
    if (!delivered) return false;
    while (grant.len) {
        uint64_t receiver = pop(&grant);
        vv_buffer words;
        if (vv_owned_channel_receive(receiver, &words, 1)) {
            while (words.len) *value ^= pop(&words);
            vv_buffer_free(&words);
        }
        end_receiver(receiver);
    }
    vv_buffer_free(&grant);
    return true;
}

static bool handoff(uint64_t seed, uint64_t *out) {
    struct transfer t = {0};
    if (!vv_buffer_init(&t.words, 1, sizeof seed)) return false;
    ((uint64_t *)t.words.data)[t.words.len++] = seed;
    if (!vv_buffer_init(&t.grant, 1, sizeof t.data)) goto words;
    if (!vv_owned_channel_new(&t.data)) goto grant;
    if (!vv_owned_channel_new(&t.courier)) {
        end_sender(t.data);
        end_receiver(t.data);
        goto grant;
    }
    ((uint64_t *)t.grant.data)[t.grant.len++] = t.data;
    pthread_t producer;
    if (pthread_create(&producer, NULL, produce, &t)) {
        end_sender(t.courier);
        end_receiver(t.courier);
        end_sender(t.data);
        goto grant;
    }
    uint64_t result = 0;
    bool received = consume(t.courier, &result);
    if (pthread_join(producer, NULL)) abort();
    if (!t.sent || !received) return false;
    *out = result;
    return true;
grant:
    discard_grants(&t.grant);
words:
    vv_buffer_free(&t.words);
    return false;
}

bool hand_delegate(uint64_t seed, uint64_t *out) {
    int prior;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return false;
    bool ok = handoff(seed, out);
    if (pthread_setcancelstate(prior, NULL)) abort();
    return ok;
}
