/* Linux x86-64 POSIX and scalar adapters. Host control flow is emitted by hostC. */
#define _POSIX_C_SOURCE 200809L
#include "adapter.h"
#include <errno.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <time.h>

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "the signal handler needs a lock-free stop flag");
static _Atomic int stop;

void host_cancel(void) { atomic_store_explicit(&stop, 1, memory_order_relaxed); }
int host_cancelled(void) { return atomic_load_explicit(&stop, memory_order_relaxed); }

static void interrupt(int signal_number) {
    (void)signal_number;
    host_cancel();
}

int host_setup_signals(void) {
    struct sigaction action = {.sa_handler = interrupt};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGINT, &action, NULL) || sigaction(SIGTERM, &action, NULL)) return -1;
    action.sa_handler = SIG_IGN;
    return sigaction(SIGPIPE, &action, NULL);
}

int host_positive(const char *text, size_t *out) {
    char *end;
    errno = 0;
    unsigned long n = strtoul(text, &end, 10);
    if (*text < '0' || *text > '9' || *end || !n || errno) return -1;
    *out = (size_t)n;
    return 0;
}

int host_file_size(int fd, size_t *out) {
    struct stat info;
    if (fstat(fd, &info) < 0) return -1;
    if (info.st_size < 0) { errno = EOVERFLOW; return -1; }
    *out = (size_t)info.st_size;
    return 0;
}

int host_clock(uint64_t *out) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) < 0) return -1;
    *out = (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
    return 0;
}

void *host_array(size_t count, size_t width) {
    if (count > SIZE_MAX / width) { errno = EOVERFLOW; return NULL; }
    return malloc(count ? count * width : 1);
}
