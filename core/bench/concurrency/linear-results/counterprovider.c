/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define lr_finish honest_finish
#define lr_take honest_take
#define main normal_histories
#include "host.c"
#undef lr_finish
#undef lr_take
#undef main

enum policy { honest, early, joined_only, lose_zero, observed_join, recovery_join,
              fail_write, fail_stat, fail_close };
static enum policy fault;
static unsigned join_attempts, join_successes;
int __real_pthread_join(pthread_t, void **);
ssize_t __real_pwrite(int, const void *, size_t, off_t);
int __real_fstat(int, struct stat *);
int __real_close(int);

int __wrap_pthread_join(pthread_t thread, void **result) {
    ++join_attempts;
    if ((fault == observed_join || fault == recovery_join) && join_attempts == 1) return EAGAIN;
    int status = __real_pthread_join(thread, result);
    join_successes += status == 0;
    return status;
}

static int fail_effect(const char *name, int fd) {
    fprintf(stderr, "inject %s %d %u %u %u %u %u\n",
            name, fd, started, made, joined, transferred, closed);
    errno = EIO;
    return -1;
}

ssize_t __wrap_pwrite(int fd, const void *p, size_t count, off_t offset) {
    if (fault == fail_write) return fail_effect("pwrite", fd);
    return __real_pwrite(fd, p, count, offset);
}

int __wrap_fstat(int fd, struct stat *st) {
    if (fault == fail_stat) return fail_effect("fstat", fd);
    return __real_fstat(fd, st);
}

int __wrap_close(int fd) {
    if (fault == fail_close && held && held->fd == fd) return fail_effect("close", fd);
    return __real_close(fd);
}

bool lr_finish(uint64_t h) {
    struct group *g = &groups[h - 1];
    for (unsigned i = 0; i < g->count; ++i) {
        struct job *j = &g->jobs[i];
        if (!j->drained && (fault == early || (fault == joined_only && j->joined))) {
            g->live = false;
            return true;
        }
    }
    return honest_finish(h);
}

bool lr_take(uint64_t h, uint64_t key, uint64_t *fd) {
    struct job *j = &groups[h - 1].jobs[key];
    if (fault == lose_zero && j->fd == 0) {
        REQUIRE(j->joined && !j->drained);
        j->drained = true;
        j->fd = -1;
        ++empty_taken;
        return false;
    }
    return honest_take(h, key, fd);
}

int main(int argc, char **argv) {
    REQUIRE(argc == 2);
    if (!strcmp(argv[1], "early")) fault = early;
    else if (!strcmp(argv[1], "joined")) fault = joined_only;
    else if (!strcmp(argv[1], "zero")) fault = lose_zero;
    else if (!strcmp(argv[1], "observed-join")) fault = observed_join;
    else if (!strcmp(argv[1], "recovery-join")) fault = recovery_join;
    else if (!strcmp(argv[1], "pwrite")) fault = fail_write;
    else if (!strcmp(argv[1], "fstat")) fault = fail_stat;
    else if (!strcmp(argv[1], "close")) fault = fail_close;
    else REQUIRE(!strcmp(argv[1], "honest"));
    if (fcntl(0, F_GETFD) != -1) {
        int status = close(0);
        REQUIRE(status == 0);
    }
    char *log = NULL;
    size_t length = 0;
    events = open_memstream(&log, &length);
    REQUIRE(events);
    uint64_t out = 151, raw = 0;
    bool ok;
    if (fault == joined_only) ok = vive_joined_unobserved(123, &out);
    else if (fault == recovery_join || fault >= fail_write) ok = vive_rejected_spawn(123, &out);
    else ok = vive_pair(123, 543, &out);
    bool kernel_fd = fcntl(0, F_GETFD) != -1;
    if (kernel_fd) {
        ssize_t count = pread(0, &raw, sizeof raw, 0);
        REQUIRE(count == sizeof raw);
    }
    struct job *second = &groups[0].jobs[1];
    char taskpath[64];
    snprintf(taskpath, sizeof taskpath, "/proc/self/task/%d", second->tid);
    pthread_mutex_lock(&lock);
    bool stranded = second->tid > 0 && !second->joined && !second->released && access(taskpath, F_OK) == 0;
    pthread_mutex_unlock(&lock);
    printf("%d %" PRIu64 " %u %u %u %u %u %d %" PRIu64 " %d %u %u\n",
           ok, out, started, joined, made, transferred, closed, kernel_fd, raw, stranded, join_attempts, join_successes);
    /* Restore process-owned resources after recording the broken grant. */
    if (stranded) {
        pthread_mutex_lock(&lock);
        release_locked(second);
        while (!second->done) pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        int status = pthread_join(second->thread, NULL);
        REQUIRE(status == 0);
        if (second->fd >= 0) {
            status = close(second->fd);
            REQUIRE(status == 0);
        }
    }
    if (kernel_fd) {
        int status = close(0);
        REQUIRE(status == 0);
    }
    int log_status = fclose(events);
    REQUIRE(log_status == 0);
    puts(log);
    free(log);
    return 0;
}
