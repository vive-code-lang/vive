/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_TEST_GUARD_H
#define VIVE_SWS_TEST_GUARD_H
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

static uintptr_t sws_test_guard_address;
static size_t sws_test_page;

static void sws_test_fault(int sig, siginfo_t *info, void *context)
{
    uintptr_t at = (uintptr_t)info->si_addr;
    _exit(at >= sws_test_guard_address && at < sws_test_guard_address + sws_test_page ? 77 : 78);
}

/* Every probe invocation owns one short-lived region and reports a fault
 * only when its address falls inside the deliberately protected page. */
static uint8_t *sws_test_guarded(size_t size, int guard_before)
{
    sws_test_page = sysconf(_SC_PAGESIZE);
    size_t n = ((size + sws_test_page - 1) / sws_test_page) * sws_test_page;
    uint8_t *region = mmap(NULL, n + sws_test_page, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (region == MAP_FAILED) exit(2);
    uint8_t *guard = guard_before ? region : region + n;
    if (mprotect(guard, sws_test_page, PROT_NONE)) exit(2);
    sws_test_guard_address = (uintptr_t)guard;
    struct sigaction action = {0};
    action.sa_sigaction = sws_test_fault;
    action.sa_flags = SA_SIGINFO;
    sigaction(SIGBUS, &action, NULL);
    sigaction(SIGSEGV, &action, NULL);
    return guard_before ? region + sws_test_page : region + n - size;
}
static inline uint8_t *sws_test_guarded_end(size_t size)
{
    return sws_test_guarded(size, 0);
}
#endif
