/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

extern bool vive_delegate(uint64_t seed, uint64_t *result);
static uint64_t lanes[2];  /* The root opens data, then courier, before dispatch. */
static size_t opened, length;
static const char *schedule;
static char history[9];
static pthread_mutex_t order_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;

void delegation_open(uint64_t id) {
    assert(opened < 2);
    lanes[opened++] = id;
}

/* The provider reports send, close sender, receive and close receiver as 0..3. */
static char label(uint64_t id, unsigned action) {
    assert(action < 4 && opened == 2);
    assert(id == lanes[0] || id == lanes[1]);
    return (id == lanes[0] ? "CDcd" : "ABab")[action];
}

/* The test may choose a worker before it acquires either provider mutex. */
void delegation_turn(uint64_t id, unsigned action) {
    if (!schedule) return;
    const char event = label(id, action);
    pthread_mutex_lock(&order_lock);
    while (length < 8 && schedule[length] != event)
        pthread_cond_wait(&changed, &order_lock);
    assert(length < 8);
    pthread_mutex_unlock(&order_lock);
}

/* Called with the actual queue mutex held, after a successful state change. */
void delegation_event(uint64_t id, unsigned action) {
    pthread_mutex_lock(&order_lock);
    const char event = label(id, action);
    assert(length < 8 && (!schedule || schedule[length] == event));
    history[length++] = event;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&order_lock);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    schedule = strcmp(argv[1], "-") == 0 ? NULL : argv[1];
    assert(!schedule || strlen(schedule) == 8);
    uint64_t seed = strtoull(argv[2], NULL, 10), result = ~seed;
    assert(vive_delegate(seed, &result) && result == seed);
    assert(opened == 2 && lanes[0] != lanes[1] && length == 8);
    puts(history);
}
