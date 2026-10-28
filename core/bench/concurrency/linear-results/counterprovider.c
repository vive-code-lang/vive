/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define lr_finish honest_finish
#define lr_take honest_take
#define main normal_histories
#include "host.c"
#undef lr_finish
#undef lr_take
#undef main

enum policy { honest, early, joined_only, lose_zero };
static enum policy fault;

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
        assert(j->joined && !j->drained);
        j->drained = true;
        j->fd = -1;
        ++empty_taken;
        return false;
    }
    return honest_take(h, key, fd);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    if (!strcmp(argv[1], "early")) fault = early;
    else if (!strcmp(argv[1], "joined")) fault = joined_only;
    else if (!strcmp(argv[1], "zero")) fault = lose_zero;
    else assert(!strcmp(argv[1], "honest"));
    if (fcntl(0, F_GETFD) != -1) assert(close(0) == 0);
    char *log = NULL;
    size_t length = 0;
    events = open_memstream(&log, &length);
    assert(events);
    uint64_t out = 151, raw = 0;
    bool ok = fault == joined_only ? vive_joined_unobserved(123, &out) : vive_pair(123, 543, &out);
    bool kernel_fd = fcntl(0, F_GETFD) != -1;
    if (kernel_fd) assert(pread(0, &raw, sizeof raw, 0) == sizeof raw);
    struct job *second = &groups[0].jobs[1];
    char taskpath[64];
    snprintf(taskpath, sizeof taskpath, "/proc/self/task/%d", second->tid);
    pthread_mutex_lock(&lock);
    bool stranded = !second->joined && !second->released && access(taskpath, F_OK) == 0;
    pthread_mutex_unlock(&lock);
    printf("%d %" PRIu64 " %u %u %u %u %u %d %" PRIu64 " %d\n",
           ok, out, started, joined, made, transferred, closed, kernel_fd, raw, stranded);
    /* Restore process-owned resources after recording the broken grant. */
    if (stranded) {
        pthread_mutex_lock(&lock);
        release_locked(second);
        while (!second->done) pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
        assert(pthread_join(second->thread, NULL) == 0);
        if (second->fd >= 0) assert(close(second->fd) == 0);
    }
    if (kernel_fd) assert(close(0) == 0);
    assert(fclose(events) == 0);
    puts(log);
    free(log);
    return 0;
}
