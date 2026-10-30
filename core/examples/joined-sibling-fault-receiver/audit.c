#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <errno.h>

struct block { void *pointer; size_t bytes; bool live; };
static struct block blocks[32];
static size_t used, releases;
static uint8_t *trace;
static unsigned starts, real_starts, joins, denials, total_denials;
static bool deny_start;

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __real_pthread_join(pthread_t, void **);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*run)(void *), void *arg) {
    ++starts;
    if (deny_start && !denials) {
        ++denials;
        ++total_denials;
        printf("start attempt=%u injected=EAGAIN\n", starts);
        return EAGAIN;
    }
    ++real_starts;
    int status = __real_pthread_create(thread, attr, run, arg);
    printf("start attempt=%u real_status=%d\n", starts, status);
    return status;
}
int __wrap_pthread_join(pthread_t thread, void **out) {
    ++joins;
    int status = __real_pthread_join(thread, out);
    printf("join attempt=%u status=%d\n", joins, status);
    return status;
}
static void *acquire(size_t bytes) {
    void *p = malloc(bytes);
    if (!p || used == 32) abort();
    blocks[used++] = (struct block){p, bytes, true};
    return p;
}
static void *resize(void *pointer, size_t bytes) {
    if (pointer) abort();
    return acquire(bytes);
}
static void discharge(void *pointer) {
    if (!pointer) return;
    size_t i = 0;
    while (i < used && blocks[i].pointer != pointer) ++i;
    if (i == used || !blocks[i].live) abort();
    blocks[i].live = false;
    ++releases;
    uint64_t first = 0;
    if (blocks[i].bytes == sizeof first) memcpy(&first, pointer, sizeof first);
    printf("free id=%zu bytes=%zu first=%llu trace=%u,%u,%u,%u,%u,%u,%u,%u\n", i + 1,
           blocks[i].bytes, (unsigned long long)first,
           trace[0], trace[1], trace[2], trace[3], trace[4], trace[5], trace[6], trace[7]);
    free(pointer);
}
#define VV_MALLOC acquire
#define VV_REALLOC resize
#define VV_FREE discharge
#ifndef GENERATED
#define GENERATED "joined.generated.c"
#endif
#include GENERATED

int main(void) {
    for (unsigned testcase = 0; testcase != 4; ++testcase) {
        uint64_t mode = testcase == 3 ? 0 : testcase;
        uint8_t marks[8] = {0};
        uint64_t answer = 1234567;
        trace = marks;
        used = releases = 0;
        starts = real_starts = joins = denials = 0;
        deny_start = testcase == 3;
        printf("begin case=%u mode=%llu deny=%u\n", testcase, (unsigned long long)mode, deny_start);
        bool ok = vive_receiver(mode, marks, sizeof marks, &answer);
        printf("end case=%u mode=%llu ok=%u answer=%llu trace=%u,%u,%u,%u,%u,%u,%u,%u allocations=%zu releases=%zu starts=%u real=%u joins=%u denied=%u\n",
               testcase, (unsigned long long)mode, ok, (unsigned long long)answer,
               marks[0], marks[1], marks[2], marks[3], marks[4], marks[5], marks[6], marks[7],
               used, releases, starts, real_starts, joins, denials);
        if (releases != used) abort();
        for (size_t i = 0; i < used; ++i) if (blocks[i].live) abort();
        if (deny_start) {
            if (ok || answer != 1234567 || marks[0] || marks[1] != 9 || marks[2] != 3 ||
                marks[3] != 202 || marks[4] || marks[5] != 222 || marks[6] != 18 || marks[7] ||
                starts != 1 || real_starts || joins || denials != 1) abort();
        } else {
            if (starts != 1 || real_starts != 1 || joins != 1 || denials || marks[4] != 21 || marks[5] || marks[6] || marks[7] != 9) abort();
            if (mode == 0) {
                if (!ok || answer != 911 || marks[1] != 9 || marks[2] != 1 || marks[3] != 201) abort();
            } else if (mode == 1) {
                if (ok || answer != 1234567 || marks[1] != 9 || marks[2] != 2 || marks[3] != 202) abort();
            } else if (ok || answer != 1234567 || marks[1] || marks[2] || marks[3]) abort();
            if (marks[0] != 171) abort();
        }
    }
    if (total_denials != 1) abort();
}
