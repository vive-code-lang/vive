// Only references in the generated host and production adapter are redirected here.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

extern int host_cancelled(void);
extern uint32_t colang_index(const uint8_t *, size_t, size_t *, size_t, size_t *, size_t *);

static int trace;
static const char *mode;
static unsigned at;
static unsigned allocations, creates, joins, closes, reads, writes;
static atomic_uint jobs, join_entered, signalled;
static pthread_t main_thread;

__attribute__((constructor)) static void start_trace(void) {
    trace = atoi(getenv("HOST_TRACE_FD"));
    mode = getenv("HOST_FAULT");
    at = (unsigned)atoi(getenv("HOST_FAULT_AT"));
    main_thread = pthread_self();
}

static void event(const char *format, ...) {
    char line[180];
    int saved = errno;
    va_list args;
    va_start(args, format);
    int length = vsnprintf(line, sizeof(line), format, args);
    va_end(args);
    write(trace, line, (size_t)length);
    errno = saved;
}

static int is(const char *name) { return strcmp(mode, name) == 0; }

static void wait_for_real_join(void) {
    char path[80], wchan[64];
    snprintf(path, sizeof(path), "/proc/self/task/%ld/wchan", (long)getpid());
    while (!atomic_load(&join_entered)) sched_yield();
    for (;;) {
        // The parent is inside our join interval and the sole child is still running.
        int fd = open(path, O_RDONLY);
        ssize_t n = read(fd, wchan, sizeof(wchan) - 1);
        close(fd);
        if (n > 0) {
            wchan[n] = '\0';
            if (strstr(wchan, "futex")) { event("blocked %s\n", wchan); return; }
        }
        sched_yield();
    }
}

static void term(void) {
    // Deliver to this process through the actual POSIX handler installed by the host.
    int rc = pthread_kill(main_thread, SIGTERM);
    event("term %d\n", rc);
}

void *__wrap_malloc(size_t n) {
    if (++allocations == at && is("oom")) {
        event("oom %zu\n", n);
        errno = ENOMEM;
        return NULL;
    }
    void *p = malloc(n);
    event("alloc %p %zu\n", p, n);
    return p;
}

void __wrap_free(void *p) {
    if (p) event("free %p\n", p);
    free(p);
}

int __wrap_open(const char *path, int flags, ...) {
    mode_t permissions = 0;
    if (flags & O_CREAT) {
        va_list args;
        va_start(args, flags);
        permissions = (mode_t)va_arg(args, int);
        va_end(args);
    }
    if (is(flags & O_WRONLY ? "fifo_output_term" : "fifo_input_term")) {
        term();
        event("stop_before_open %d\n", host_cancelled());
    }
    int fd = open(path, flags, permissions);
    event("open %d %d %d\n", fd, flags, fd < 0 ? errno : 0);
    return fd;
}

int __wrap_close(int fd) {
    int r = close(fd);
    if (++closes == at && is("close_eintr") && r == 0) {
        // Linux-style late error: the descriptor was already consumed.
        errno = EINTR;
        r = -1;
    }
    event("close %d %d %d\n", fd, r, r < 0 ? errno : 0);
    return r;
}

ssize_t __wrap_read(int fd, void *p, size_t n) {
    unsigned i = ++reads;
    ssize_t r;
    if (is("io_retry") && i == 1) { errno = EINTR; r = -1; }
    else if (is("read_error") && i == 1) { errno = EIO; r = -1; }
    else r = read(fd, p, is("io_retry") && i == 2 ? n / 2 : n);
    event("read %d %" PRIuPTR " %zu %zd %d\n", fd, (uintptr_t)p, n, r, r < 0 ? errno : 0);
    return r;
}

ssize_t __wrap_write(int fd, const void *p, size_t n) {
    unsigned i = ++writes;
    ssize_t r;
    if (is("io_retry") && i == 1) { errno = EINTR; r = -1; }
    else if (is("partial_write") && i == 2) { errno = EIO; r = -1; }
    else {
        int short_call = (is("io_retry") && i == 2) || (is("partial_write") && i == 1);
        r = write(fd, p, short_call ? n / 2 : n);
    }
    event("write %d %" PRIuPTR " %zu %zd %d\n", fd, (uintptr_t)p, n, r, r < 0 ? errno : 0);
    return r;
}

int __wrap_pthread_create(pthread_t *id, const pthread_attr_t *attr,
                          void *(*start)(void *), void *arg) {
    unsigned i = ++creates;
    if (i == at && is("create_error")) { event("create_error %d\n", EAGAIN); return EAGAIN; }
    int rc = pthread_create(id, attr, start, arg);
    if (rc == 0) event("spawn %lu\n", (unsigned long)*id);
    else event("create_error %d\n", rc);
    if (i == at && rc == 0 && is("start_term")) term();
    return rc;
}

int __wrap_pthread_join(pthread_t id, void **result) {
    unsigned i = ++joins;
    event("joining %lu\n", (unsigned long)id);
    if (i == at && is("join_error")) { event("join_error %d\n", EINVAL); return EINVAL; }
    if (is("join_term") && i == 1) atomic_store(&join_entered, 1);
    int rc = pthread_join(id, result);
    if (rc == 0) event("joined %lu\n", (unsigned long)id);
    else event("join_error %d\n", rc);
    return rc;
}

uint32_t __wrap_colang_index(const uint8_t *p, size_t n, size_t *a, size_t capacity,
                             size_t *written, size_t *offset) {
    atomic_fetch_add(&jobs, 1);
    int cancel_case = is("job_term") || is("join_term");
    if (cancel_case) event("index %lu\n", (unsigned long)pthread_self());
    uint32_t rc = colang_index(p, n, a, capacity, written, offset);
    if (cancel_case && !pthread_equal(pthread_self(), main_thread) && !atomic_exchange(&signalled, 1)) {
        if (is("join_term")) wait_for_real_join();
        term();
        // Keep the first worker in its job until the real signal handler has run.
        while (!host_cancelled()) sched_yield();
        event("ack %lu\n", (unsigned long)pthread_self());
    }
    return rc;
}

__attribute__((destructor)) static void finish_trace(void) {
    event("jobs %u\n", atomic_load(&jobs));
}
