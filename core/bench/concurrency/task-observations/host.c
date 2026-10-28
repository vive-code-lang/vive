/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>

static void require(bool ok, const char *expression, const char *file, int line) {
    if (ok) return;
    fprintf(stderr, "%s:%d: %s\n", file, line, expression);
    abort();
}
#define REQUIRE(test) require((test), #test, __FILE__, __LINE__)

bool vive_exercise(uint64_t, uint64_t, uint64_t *);
bool vive_empty(uint64_t *);
bool vive_collection(uint64_t, uint64_t, uint64_t *);
bool vive_reuse(uint64_t, uint64_t, uint64_t *);

struct child {
    pthread_t thread;
    pid_t tid;
    uint64_t value;
    bool released, done, joined;
};
struct group {
    struct child children[2];
    unsigned count, joined;
    bool open, closing;
};
static struct group groups[2];
static FILE *retire_log;
static unsigned retired_count, last_group, last_key;
static pid_t first_retired_tid;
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
        REQUIRE(groups[i].joined == groups[i].count);
        groups[i] = (struct group){.open = true};
        *out = i + 1;
        return true;
    }
    return false;
}

bool task_scope_spawn(uint64_t handle, uint64_t value, uint64_t *key) {
    struct group *g = &groups[handle - 1];
    REQUIRE(g->open && !g->closing);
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
    REQUIRE(g->open && !g->closing && key < g->count);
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
    REQUIRE(g->open);
    /* The first attempt can make irrevocable progress before refusing. */
    bool first = !g->closing;
    g->closing = true;
    unsigned limit = first && g->count ? 1 : g->count;
    pthread_mutex_lock(&lock);
    for (unsigned i = g->joined; i < limit; ++i) g->children[i].released = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    for (; g->joined < limit; ++g->joined) {
        struct child *c = &g->children[g->joined];
        REQUIRE(!c->joined);
        int status = pthread_join(c->thread, NULL);
        if (status != 0) return false;
        REQUIRE(c->done);
        c->joined = true;
    }
    if (first) {
        partial += g->joined > 0;
        return false;
    }
    for (unsigned i = 0; i < g->count; ++i) {
        struct child *c = &g->children[i];
        REQUIRE(c->joined && c->tid > 0 && c->tid != getpid());
        if (retired_count == 0) first_retired_tid = c->tid;
        ++retired_count;
        last_group = (unsigned)(handle - 1);
        last_key = i;
        fprintf(retire_log, " %u/%u/%d", last_group, i, c->tid);
    }
    g->open = false;
    return true;
}

bool task_checkpoint(uint64_t stage) {
    ++stages;
    pthread_mutex_lock(&lock);
    struct group *a = &groups[0], *b = &groups[1];
    if (stage == 4 || stage == 5) {
        REQUIRE(opens == 3 && b->open && b->count == 1 && !b->children[0].released);
        REQUIRE(retired_count == stage - 3 && stages == stage - 3);
        REQUIRE(last_group == 0 && last_key == 0);
        struct child *ready;
        if (stage == 4) {
            REQUIRE(a->open && !a->closing && !a->joined && a->count == 1);
            REQUIRE(a->children[0].tid != first_retired_tid && !a->children[0].done);
            ready = &a->children[0];
        } else {
            REQUIRE(!a->open);
            ready = &b->children[0];
        }
        ready->released = true;
        pthread_cond_broadcast(&changed);
        while (!ready->done) pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        return true;
    }
    if (stage == 3) {
        REQUIRE(stages == 1 && a->open && a->count == 2 && !b->open);
        for (unsigned i = 0; i < 2; ++i) a->children[i].released = true;
        pthread_cond_broadcast(&changed);
        while (!a->children[0].done || !a->children[1].done)
            pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        return true;
    }
    REQUIRE(stage == stages);
    REQUIRE(a->count == 2 && b->count == 2 && b->open && full == 1);
    for (unsigned i = 0; i < 2; ++i) {
        REQUIRE(!b->children[i].released && !b->children[i].done);
        REQUIRE(a->children[i].joined == (stage == 2));
    }
    if (stage == 1) REQUIRE(a->open);
    else {
        REQUIRE(stage == 2 && !a->open && pending == 1);
        b->children[0].released = true;
        pthread_cond_broadcast(&changed);
        while (!b->children[0].done) pthread_cond_wait(&changed, &lock);
    }
    pthread_mutex_unlock(&lock);
    return true;
}

static void run(unsigned mode, uint64_t a, uint64_t b) {
    static const struct {
        unsigned opens, full, pending, reads, stages, partial, workers;
    } expected[] = {
        {2, 1, 1, 1, 2, 2, 4}, /* two simultaneous groups */
        {1, 0, 0, 0, 0, 0, 0}, /* first open denied */
        {2, 0, 0, 0, 0, 0, 0}, /* second open denied */
        {2, 0, 0, 0, 0, 1, 1}, /* collection growth denied */
        {1, 0, 0, 0, 0, 0, 0}, /* empty group */
        {1, 0, 0, 2, 1, 1, 2}, /* two stored results */
        {3, 0, 0, 2, 2, 3, 3}, /* retire, reopen, sibling */
    };
    /* Each call starts with both slots retired; their storage is reused. */
    REQUIRE(!groups[0].open && !groups[1].open);
    retired_count = 0;
    char *workers = NULL;
    size_t bytes = 0;
    retire_log = open_memstream(&workers, &bytes);
    REQUIRE(retire_log);
    opens = full = pending = reads = stages = partial = 0;
    deny_open = mode == 1 ? 1 : mode == 2 ? 2 : 0;
    deny_growth = mode == 3;
    uint64_t out = 157, answer;
    bool ok;
    switch (mode) {
    case 6: ok = vive_reuse(a, b, &out); answer = a * 33 + b; break;
    case 5: ok = vive_collection(a, b, &out); answer = b * 33 + a; break;
    case 4: ok = vive_empty(&out); answer = 1; break;
    default: ok = vive_exercise(a, b, &out); answer = mode == 0 ? b : 157;
    }
    REQUIRE(ok == (mode == 0 || mode >= 4));
    REQUIRE(out == answer);
    REQUIRE(opens == expected[mode].opens && full == expected[mode].full && pending == expected[mode].pending);
    REQUIRE(stages == expected[mode].stages && reads == expected[mode].reads && partial == expected[mode].partial);
    int log_status = fclose(retire_log);
    REQUIRE(log_status == 0);
    printf("%u %" PRIu64 " %" PRIu64 " %d %" PRIu64 " %u %u %u %u %u %u%s\n", mode, a, b,
           ok, out, opens, full, pending, reads, stages, partial, workers);
    free(workers);
    REQUIRE(!groups[0].open && !groups[1].open);
    REQUIRE(retired_count == expected[mode].workers);
}

int main(void) {
    const uint64_t words[] = {0, 1, UINT64_C(1) << 63, UINT64_MAX};
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = 0; j < 4; ++j) run(0, words[i], words[j]);
    for (unsigned mode = 1; mode <= 4; ++mode) run(mode, 41, 43);
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = 0; j < 4; ++j) run(5, words[i], words[j]);
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = 0; j < 4; ++j) run(6, words[i], words[j]);
    return 0;
}
