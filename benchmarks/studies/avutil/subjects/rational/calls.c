/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sched.h>
#endif
#include "inputs.h"

static uint64_t now(clockid_t clock)
{
    struct timespec t;
    if(clock_gettime(clock,&t)) exit(1);
    return (uint64_t)t.tv_sec*1000000000u+t.tv_nsec;
}
static int cpu(void) {
#ifdef __linux__
    return sched_getcpu();
#else
    return -1;
#endif
}
int main(int argc,char **argv)
{
    if(argc!=3) return 2;
    int op=atoi(argv[1]); size_t iterations=strtoul(argv[2],NULL,10);
    prepare();
    uint64_t warm=time_calls(op,SIZE);
    struct rusage r0,r1;
    getrusage(RUSAGE_SELF,&r0);
    int cpu0=cpu(); uint64_t utc0=now(CLOCK_REALTIME), thread0=now(CLOCK_THREAD_CPUTIME_ID), start=now(CLOCK_MONOTONIC_RAW);
    uint64_t sum=time_calls(op,iterations);
    uint64_t ns=now(CLOCK_MONOTONIC_RAW)-start, thread=now(CLOCK_THREAD_CPUTIME_ID)-thread0, utc1=now(CLOCK_REALTIME); int cpu1=cpu();
    getrusage(RUSAGE_SELF,&r1);
    printf("%ld %d %d %zu %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %lu %lu %"PRIu64" %"PRIu64"\n",(long)getpid(),cpu0,cpu1,iterations,ns,thread,utc0,utc1,r1.ru_nvcsw-r0.ru_nvcsw,r1.ru_nivcsw-r0.ru_nivcsw,warm,sum);
    return 0;
}
