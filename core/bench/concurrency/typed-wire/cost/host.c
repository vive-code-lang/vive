/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

typedef bool (*entry)(uint64_t, uint64_t *);
#ifdef MATCH_PROVIDER
extern bool hand_delegate(uint64_t, uint64_t *);
#endif
extern bool vive_delegate(uint64_t, uint64_t *);
extern bool rust_delegate(uint64_t, uint64_t *);
extern bool cpp_delegate(uint64_t, uint64_t *);

static void *echo(void *p) { return p; }
static bool thread_only(uint64_t seed, uint64_t *out) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, echo, &seed)) return false;
    void *value;
    if (pthread_join(thread, &value)) abort();
    *out = *(uint64_t *)value;
    return true;
}

static uint64_t now(clockid_t clock) {
    struct timespec ts;
    if (clock_gettime(clock, &ts)) abort();
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static uint64_t calls(entry run, uint64_t salt, size_t count) {
    uint64_t sum = 0;
    for (size_t i = 0; i < count; ++i) {
        salt = salt * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        uint64_t result = ~salt;
        if (!run(salt, &result) || result != salt) abort();
        sum += result;
    }
    return sum;
}

#ifndef HANDOFF_WARMUPS
#define HANDOFF_WARMUPS 12
#endif

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    entry run = !strcmp(argv[1],"vive") ? vive_delegate : !strcmp(argv[1],"rust") ? rust_delegate :
        !strcmp(argv[1],"cpp") ? cpp_delegate : !strcmp(argv[1],"thread") ? thread_only : NULL;
#ifdef MATCH_PROVIDER
    if (!strcmp(argv[1],"hand")) run = hand_delegate;
#endif
    if (!run) return 2;
    size_t count = strtoull(argv[2], NULL, 10);
    uint64_t salt = strtoull(argv[3], NULL, 10);
    calls(run, salt ^ UINT64_MAX, HANDOFF_WARMUPS);
    struct rusage a, b;
    getrusage(RUSAGE_SELF, &a);
    uint64_t wall = now(CLOCK_MONOTONIC_RAW), cpu = now(CLOCK_PROCESS_CPUTIME_ID);
    uint64_t sum = calls(run, salt, count);
    cpu = now(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    wall = now(CLOCK_MONOTONIC_RAW) - wall;
    getrusage(RUSAGE_SELF, &b);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %ld %ld\n",
           wall,cpu,sum,b.ru_nvcsw-a.ru_nvcsw,b.ru_nivcsw-a.ru_nivcsw);
}
