/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

bool vive_exercise(uint64_t, uint64_t, uint64_t *);
bool vive_empty(uint64_t *);
bool vive_collection(uint64_t, uint64_t, uint64_t *);

struct child {
    pthread_t thread;
    pid_t tid;
    uint64_t value;
    bool released, done, joined;
};
struct group {
    struct child children[2];
    unsigned count, joined;
    bool open, close_refused;
};
static struct group groups[2];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static unsigned opens, deny_open, full, pending, reads, stages, partial;
static bool deny_growth;

void *observations_realloc(void *p, size_t bytes) {
    return deny_growth ? NULL : realloc(p, bytes);
}

static void *work(void *data) {
    struct child *c = data;
    pthread_mutex_lock(&lock);
    c->tid = (pid_t)syscall(SYS_gettid);
    pthread_cond_broadcast(&changed);
    while (!c->released) pthread_cond_wait(&changed, &lock);
    c->done = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return NULL;
}

bool task_scope_open(uint64_t *out) {
    if (++opens == deny_open) return false;
    for (unsigned i = 0; i < 2; ++i) {
        if (groups[i].open) continue;
        groups[i].open = true;
        *out = i + 1;
        return true;
    }
    return false;
}

bool task_scope_spawn(uint64_t handle, uint64_t value, uint64_t *key) {
    struct group *g = &groups[handle - 1];
    assert(g->open && !g->close_refused);
    if (g->count == 2) { ++full; return false; }
    struct child *c = &g->children[g->count];
    c->value = value;
    pthread_mutex_lock(&lock);
    if (pthread_create(&c->thread, NULL, work, c) != 0) {
        pthread_mutex_unlock(&lock);
        return false;
    }
    while (!c->tid) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
    *key = g->count++;
    return true;
}

bool task_scope_read(uint64_t handle, uint64_t key, uint64_t *value) {
    struct group *g = &groups[handle - 1];
    assert(g->open && !g->close_refused && key < g->count);
    struct child *c = &g->children[key];
    pthread_mutex_lock(&lock);
    bool ready = c->done;
    if (ready) { *value = c->value; ++reads; }
    else ++pending;
    pthread_mutex_unlock(&lock);
    return ready;
}

bool task_scope_close(uint64_t handle) {
    struct group *g = &groups[handle - 1];
    assert(g->open);
    /* The first attempt can make irrevocable progress before refusing. */
    bool first = !g->close_refused;
    unsigned limit = first && g->count ? 1 : g->count;
    pthread_mutex_lock(&lock);
    for (unsigned i = g->joined; i < limit; ++i) g->children[i].released = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    for (; g->joined < limit; ++g->joined) {
        struct child *c = &g->children[g->joined];
        assert(!c->joined);
        assert(pthread_join(c->thread, NULL) == 0 && c->done);
        c->joined = true;
    }
    if (first) {
        g->close_refused = true;
        partial += g->joined > 0;
        return false;
    }
    g->open = false;
    return true;
}

bool task_checkpoint(uint64_t stage) {
    ++stages;
    pthread_mutex_lock(&lock);
    struct group *a = &groups[0], *b = &groups[1];
    if (stage == 3) {
        assert(stages == 1 && a->open && a->count == 2 && !b->open);
        for (unsigned i = 0; i < 2; ++i) a->children[i].released = true;
        pthread_cond_broadcast(&changed);
        while (!a->children[0].done || !a->children[1].done)
            pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        return true;
    }
    assert(stage == stages);
    assert(a->count == 2 && b->count == 2 && b->open && full == 1);
    for (unsigned i = 0; i < 2; ++i) {
        assert(!b->children[i].released && !b->children[i].done);
        assert(a->children[i].joined == (stage == 2));
    }
    if (stage == 1) assert(a->open);
    else {
        assert(stage == 2 && !a->open && pending == 1);
        b->children[0].released = true;
        pthread_cond_broadcast(&changed);
        while (!b->children[0].done) pthread_cond_wait(&changed, &lock);
    }
    pthread_mutex_unlock(&lock);
    return true;
}

static void run(unsigned mode, uint64_t a, uint64_t b) {
    /* Two groups, first or second open refusal, failed growth, empty, LIFO. */
    memset(groups, 0, sizeof groups);
    opens = full = pending = reads = stages = partial = 0;
    deny_open = mode == 1 ? 1 : mode == 2 ? 2 : 0;
    deny_growth = mode == 3;
    uint64_t out = 157;
    bool ok = mode == 5 ? vive_collection(a, b, &out)
              : mode == 4 ? vive_empty(&out) : vive_exercise(a, b, &out);
    assert(ok == (mode == 0 || mode == 4 || mode == 5));
    assert(out == (mode == 5 ? b * 33 + a : mode == 0 ? b : mode == 4 ? 1 : 157));
    assert(stages == (mode == 5 ? 1 : mode == 0 ? 2 : 0));
    assert(reads == (mode == 5 ? 2 : mode == 0 ? 1 : 0));
    unsigned joined = 0;
    assert(partial == (mode == 0 ? 2 : mode == 3 || mode == 5 ? 1 : 0));
    printf("%u %" PRIu64 " %" PRIu64 " %d %" PRIu64 " %u %u %u %u %u %u", mode, a, b,
           ok, out, opens, full, pending, reads, stages, partial);
    for (unsigned g = 0; g < 2; ++g) {
        assert(!groups[g].open);
        for (unsigned i = 0; i < groups[g].count; ++i) {
            struct child *c = &groups[g].children[i];
            assert(c->joined && c->tid > 0 && c->tid != getpid());
            printf(" %u/%u/%d", g, i, c->tid);
            ++joined;
        }
    }
    assert(joined == (mode == 0 ? 4 : mode == 5 ? 2 : mode == 3 ? 1 : 0));
    putchar('\n');
}

int main(void) {
    const uint64_t words[] = {0, 1, UINT64_C(1) << 63, UINT64_MAX};
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = 0; j < 4; ++j) run(0, words[i], words[j]);
    for (unsigned mode = 1; mode <= 4; ++mode) run(mode, 41, 43);
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = 0; j < 4; ++j) run(5, words[i], words[j]);
}
