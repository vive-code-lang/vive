/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "provider.h"
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static void require(bool ok, const char *expression, const char *file, int line) {
    if (ok) return;
    fprintf(stderr, "%s:%d: %s\n", file, line, expression);
    abort();
}
#define REQUIRE(test) require((test), #test, __FILE__, __LINE__)

struct job {
    pthread_t thread;
    pid_t tid;
    uint64_t value;
    unsigned mode;
    bool released, done, joined, drained;
    int fd;
};
struct group { struct job jobs[2]; unsigned count; bool live; };
struct file {
    struct file *next;
    int fd;
    ino_t identity;
    uint64_t value;
    bool refused;
};

static struct group groups[2];
static struct file *held;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static FILE *events;
static bool deny_open, deny_initial, deny_growth;
static unsigned started, made, absent, joined, transferred, closed, closes_refused;
static unsigned pending, finish_refused, growth_refused, picks_pending, empty_taken;
static unsigned joined_file_refused, retained_reads;

void *lr_vector_grow(void *p, size_t bytes) {
    if ((p && deny_growth) || (!p && deny_initial)) { ++growth_refused; return NULL; }
    return realloc(p, bytes);
}

static ino_t identity(int fd) {
    struct stat st;
    int status = fstat(fd, &st);
    REQUIRE(status == 0);
    return st.st_ino;
}

static void *worker(void *data) {
    struct job *j = data;
    pthread_mutex_lock(&lock);
    j->tid = (pid_t)syscall(SYS_gettid);
    pthread_cond_broadcast(&changed);
    while (!j->released) pthread_cond_wait(&changed, &lock);
    j->fd = j->mode == 1 ? openat(-1, "vive-child", O_RDONLY | O_CLOEXEC)
                          : memfd_create("vive-result", MFD_CLOEXEC);
    if (j->fd < 0) {
        REQUIRE(j->mode == 1 && errno == EBADF);
        ++absent;
    } else {
        ssize_t written = pwrite(j->fd, &j->value, sizeof j->value, 0);
        REQUIRE(written == sizeof j->value);
        fprintf(events, " F%d/%ju", j->fd, (uintmax_t)identity(j->fd));
        ++made;
    }
    j->done = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return NULL;
}

bool lr_open(uint64_t *out) {
    if (deny_open) return false;
    for (unsigned i = 0; i < 2; ++i) {
        struct group *g = &groups[i];
        if (g->live) continue;
        for (unsigned k = 0; k < g->count; ++k)
            REQUIRE(g->jobs[k].joined && g->jobs[k].drained && g->jobs[k].fd == -1);
        *g = (struct group){.live = true};
        *out = i + 1;
        return true;
    }
    return false;
}

bool lr_spawn(uint64_t h, uint64_t value, uint64_t mode, uint64_t *key) {
    struct group *g = &groups[h - 1];
    REQUIRE(g->live);
    if (mode == 2 || g->count == 2) return false;
    struct job *j = &g->jobs[g->count];
    *j = (struct job){.value = value, .mode = (unsigned)mode, .fd = -1};
    pthread_mutex_lock(&lock);
    if (pthread_create(&j->thread, NULL, worker, j) != 0) {
        pthread_mutex_unlock(&lock);
        return false;
    }
    while (!j->tid) pthread_cond_wait(&changed, &lock);
    fprintf(events, " W%" PRIu64 "/%u/%d", h, g->count, j->tid);
    pthread_mutex_unlock(&lock);
    *key = g->count++;
    ++started;
    return true;
}

static bool join_completed(uint64_t h, unsigned key) {
    struct job *j = &groups[h - 1].jobs[key];
    if (j->joined) return true;
    int status = pthread_join(j->thread, NULL);
    if (status != 0) return false;
    REQUIRE(j->done);
    j->joined = true;
    ++joined;
    fprintf(events, " J%" PRIu64 "/%u/%d", h, key, j->tid);
    return true;
}

bool lr_ready(uint64_t h, uint64_t key) {
    struct group *g = &groups[h - 1];
    REQUIRE(g->live && key < g->count && !g->jobs[key].drained);
    pthread_mutex_lock(&lock);
    bool done = g->jobs[key].done;
    pthread_mutex_unlock(&lock);
    if (done && join_completed(h, (unsigned)key)) return true;
    ++pending;
    return false;
}

static void release_locked(struct job *j) {
    j->released = true;
    pthread_cond_broadcast(&changed);
}

bool lr_next(uint64_t h, uint64_t *key) {
    struct group *g = &groups[h - 1];
    REQUIRE(g->live);
    for (unsigned i = 0; i < g->count; ++i) {
        struct job *j = &g->jobs[i];
        if (j->drained) continue;
        pthread_mutex_lock(&lock);
        if (!j->released) {
            release_locked(j);
            ++picks_pending;
            pthread_mutex_unlock(&lock);
            return false;
        }
        while (!j->done) pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        if (!join_completed(h, i)) return false;
        *key = i;
        return true;
    }
    return false;
}

bool lr_take(uint64_t h, uint64_t key, uint64_t *fd) {
    struct group *g = &groups[h - 1];
    REQUIRE(g->live && key < g->count);
    struct job *j = &g->jobs[key];
    REQUIRE(j->joined && !j->drained);
    j->drained = true;
    if (j->fd < 0) { ++empty_taken; return false; }
    struct file *f = malloc(sizeof *f);
    REQUIRE(f);
    *f = (struct file){.next = held, .fd = j->fd, .identity = identity(j->fd), .value = j->value};
    held = f;
    fprintf(events, " T%d/%ju", f->fd, (uintmax_t)f->identity);
    *fd = (uint64_t)f->fd;
    j->fd = -1;
    ++transferred;
    return true;
}

bool lr_finish(uint64_t h) {
    struct group *g = &groups[h - 1];
    REQUIRE(g->live);
    for (unsigned i = 0; i < g->count; ++i) {
        if (!g->jobs[i].drained) {
            ++finish_refused;
            if (g->jobs[i].joined && g->jobs[i].fd >= 0) {
                ++joined_file_refused;
                fprintf(events, " U%d/%ju", g->jobs[i].fd, (uintmax_t)identity(g->jobs[i].fd));
            }
            return false;
        }
        REQUIRE(g->jobs[i].joined && g->jobs[i].fd == -1);
    }
    g->live = false;
    fprintf(events, " E%" PRIu64, h);
    return true;
}

bool lr_peek(uint64_t fd, uint64_t *value) {
    struct file *f = held;
    while (f && f->fd != (int)fd) f = f->next;
    REQUIRE(f != NULL);
    ino_t current = identity(f->fd);
    REQUIRE(current == f->identity);
    if (pread(f->fd, value, sizeof *value, 0) != sizeof *value) return false;
    REQUIRE(*value == f->value);
    if (f->refused) ++retained_reads;
    fprintf(events, " I%d/%ju", f->fd, (uintmax_t)f->identity);
    return true;
}

bool lr_close(uint64_t fd) {
    struct file **link = &held;
    while (*link && (*link)->fd != (int)fd) link = &(*link)->next;
    struct file *f = *link;
    REQUIRE(f != NULL);
    ino_t current = identity(f->fd);
    REQUIRE(current == f->identity);
    if (!f->refused) {
        f->refused = true;
        ++closes_refused;
        return false;
    }
    int status = close(f->fd);
    REQUIRE(status == 0);
    int remaining = fcntl(f->fd, F_GETFD);
    REQUIRE(remaining == -1 && errno == EBADF);
    fprintf(events, " C%d/%ju", f->fd, (uintmax_t)f->identity);
    *link = f->next;
    free(f);
    ++closed;
    return true;
}
