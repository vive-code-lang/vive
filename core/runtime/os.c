// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// POSIX supplies descriptors and errno. Vive owns their lifetimes and byte views.
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netinet/in.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifdef __APPLE__
#include <crt_externs.h>
#define environ (*_NSGetEnviron())
#else
extern char **environ;
#endif

typedef uint64_t word;

static bool failed(word *error, int code) {
    *error = (word)code;
    return false;
}

static bool result(int64_t value, word *out, word *error) {
    if (value == -1) return failed(error, errno);
    *out = (word)value;
    return true;
}

// Only the adapter needs NUL termination. Reject embedded NUL to avoid
// operating on a different file from the one named by the caller.
static char *cstring(const uint8_t *src, size_t size, word *error) {
    if (size && memchr(src, 0, size)) {
        *error = EINVAL;
        return NULL;
    }
    char *s = malloc(size + 1);
    if (!s) {
        *error = ENOMEM;
        return NULL;
    }
    if (size) memcpy(s, src, size);
    s[size] = 0;
    return s;
}

bool vv_os_open(const uint8_t *src, size_t size, word mode, word *fd, word *error) {
    static const int flags[] = { O_RDONLY, O_RDWR | O_CREAT, O_RDWR | O_CREAT | O_TRUNC,
                                 O_RDWR | O_CREAT | O_EXCL, O_WRONLY | O_CREAT | O_APPEND,
                                 O_RDONLY | O_DIRECTORY };
    if (mode >= sizeof flags / sizeof *flags) return failed(error, EINVAL);
    char *path = cstring(src, size, error);
    if (!path) return false;
    int f;
    do f = open(path, flags[mode] | O_CLOEXEC, 0666); while (f < 0 && errno == EINTR);
    bool ok = result(f, fd, error);
    free(path);
    return ok;
}

bool vv_os_dup(word fd, word *other, word *error) {
    return result(fcntl((int)fd, F_DUPFD_CLOEXEC, 0), other, error);
}

bool vv_os_close(word fd, word *error) {
    // A concurrent opener can already own this number after an error.
    return close((int)fd) == 0 || failed(error, errno);
}

bool vv_os_seek(word fd, word offset, word origin, word *pos, word *error) {
    static const int whence[] = { SEEK_SET, SEEK_CUR, SEEK_END };
    if (origin >= sizeof whence / sizeof *whence) return failed(error, EINVAL);
    return result(lseek((int)fd, (int64_t)offset, whence[origin]), pos, error);
}

bool vv_os_sync(word fd, word *error) {
    int status;
    do status = fsync((int)fd); while (status < 0 && errno == EINTR);
    return status == 0 || failed(error, errno);
}

bool vv_os_lock(word fd, word *error) {
    return flock((int)fd, LOCK_EX | LOCK_NB) == 0 || failed(error, errno);
}

bool vv_os_truncate(word fd, word length, word *error) {
    return ftruncate((int)fd, (off_t)length) == 0 || failed(error, errno);
}

bool vv_os_read(word fd, uint8_t *dst, size_t size, word *n, word *error) {
    ssize_t count;
    do count = read((int)fd, dst, size); while (count < 0 && errno == EINTR);
    return result(count, n, error);
}

bool vv_os_write(word fd, word socket, const uint8_t *src, size_t size, word *n, word *error) {
    ssize_t count;
    do count = socket ? send((int)fd, src, size, MSG_NOSIGNAL) : write((int)fd, src, size);
    while (count < 0 && errno == EINTR);
    return result(count, n, error);
}

static bool discard_fd(int fd, word *error) {
    *error = (word)errno;
    close(fd);
    return false;
}

bool vv_os_socket(word address, word port, word server, word *fd, word *error) {
    if (address > UINT32_MAX || port > UINT16_MAX) return failed(error, EINVAL);
    struct sockaddr_in endpoint = { .sin_family = AF_INET, .sin_port = htons((uint16_t)port),
                                    .sin_addr.s_addr = htonl((uint32_t)address) };
    int kind = SOCK_STREAM;
#ifdef SOCK_CLOEXEC
    kind |= SOCK_CLOEXEC;
#endif
    int s = socket(AF_INET, kind, 0);
    if (s < 0) return failed(error, errno);
#ifndef SOCK_CLOEXEC
    if (fcntl(s, F_SETFD, FD_CLOEXEC) < 0) return discard_fd(s, error);
#endif
    if (server) {
        int yes = 1;
        if (setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes) < 0 ||
            fcntl(s, F_SETFL, O_NONBLOCK) < 0 ||
            bind(s, (struct sockaddr *)&endpoint, sizeof endpoint) < 0 ||
            listen(s, SOMAXCONN) < 0) return discard_fd(s, error);
    } else if (connect(s, (struct sockaddr *)&endpoint, sizeof endpoint) < 0) {
        return discard_fd(s, error);
    }
    *fd = (word)s;
    return true;
}

bool vv_os_port(word fd, word *port, word *error) {
    struct sockaddr_in addr;
    socklen_t length = sizeof addr;
    if (getsockname((int)fd, (struct sockaddr *)&addr, &length) < 0) return failed(error, errno);
    *port = ntohs(addr.sin_port);
    return true;
}

bool vv_os_wait(word fd, word millis, word accepting, word *out, word *error) {
    struct pollfd pfd = { .fd = (int)fd, .events = POLLIN };
    int timeout = millis == UINT64_MAX ? -1 : millis > INT_MAX ? INT_MAX : (int)millis;
    int ready = poll(&pfd, 1, timeout);
    if (ready == 0) return failed(error, ETIMEDOUT);
    if (ready < 0) return failed(error, errno == EINTR ? ETIMEDOUT : errno);
    if (pfd.revents & POLLNVAL) return failed(error, EBADF);
    if (!accepting) {
        *out = 1;
        return true;
    }
#ifdef __linux__
    int s = accept4((int)fd, NULL, NULL, SOCK_CLOEXEC);
#else
    int s = accept((int)fd, NULL, NULL);
    // BSD sockets inherit nonblocking mode from the listener.
    if (s >= 0 && (fcntl(s, F_SETFD, FD_CLOEXEC) < 0 || fcntl(s, F_SETFL, 0) < 0))
        return discard_fd(s, error);
#endif
    if (s < 0 && (errno == EAGAIN || errno == EINTR || errno == ECONNABORTED))
        return failed(error, ETIMEDOUT);
    return result(s, out, error);
}

bool vv_os_shutdown(word fd, word *error) {
    return shutdown((int)fd, SHUT_RDWR) == 0 || failed(error, errno);
}

bool vv_os_error_kind(word code, word *kind) {
    switch (code) {
    case EINTR: *kind = 1; break;
    case ETIMEDOUT: *kind = 2; break;
    case ENOENT: *kind = 3; break;
    case EEXIST: *kind = 4; break;
    case EACCES: case EPERM: *kind = 5; break;
    case EAGAIN: *kind = 6; break;
    case EPIPE: case ECONNRESET: *kind = 7; break;
    case EINVAL: *kind = 8; break;
    case ENOMEM: *kind = 9; break;
    case ENOSPC: *kind = 10; break;
    default: *kind = 0; break;
    }
    return true;
}

bool vv_os_error_message(word code, uint8_t *dst, size_t capacity, word *size, word *error) {
    if (!capacity) return failed(error, ERANGE);
    char *buf = (char *)dst;
#if defined(__GLIBC__) && defined(_GNU_SOURCE)
    char *text = strerror_r((int)code, buf, capacity);
    size_t n = strlen(text);
    if (n >= capacity) return failed(error, ERANGE);
    if (text != buf) memcpy(buf, text, n + 1);
#else
    int rc = strerror_r((int)code, buf, capacity);
    if (rc) return failed(error, rc);
#endif
    *size = strlen(buf);
    return true;
}

static bool timestamp(clockid_t clock, word *nanos, word *error) {
    struct timespec t;
    if (clock_gettime(clock, &t) < 0) return failed(error, errno);
    *nanos = (word)t.tv_sec * 1000000000 + (word)t.tv_nsec;
    return true;
}

bool vv_os_now(word *nanos, word *error) {
    return timestamp(CLOCK_REALTIME, nanos, error);
}

bool vv_os_monotonic(word *nanos, word *error) {
    return timestamp(CLOCK_MONOTONIC, nanos, error);
}

bool vv_os_sleep(word nanos, word *error) {
    struct timespec t = { .tv_sec = nanos / 1000000000, .tv_nsec = nanos % 1000000000 };
    while (nanosleep(&t, &t) < 0)
        if (errno != EINTR) return failed(error, errno);
    return true;
}

static int argument_count;
static char **arguments;

// Called once by a native program before any Vive workers start.
void vv_os_init(int argc, char **argv) {
    argument_count = argc;
    arguments = argv;
    signal(SIGPIPE, SIG_IGN);
}

bool vv_os_argc(word *count) {
    *count = (word)argument_count;
    return true;
}

bool vv_os_arg_size(word index, word *size, word *error) {
    if (index >= (word)argument_count) return failed(error, EINVAL);
    *size = strlen(arguments[index]);
    return true;
}

bool vv_os_arg_copy(word index, uint8_t *dst, size_t capacity, word *error) {
    word size;
    if (!vv_os_arg_size(index, &size, error)) return false;
    if (size > capacity) return failed(error, ERANGE);
    if (size) memcpy(dst, arguments[index], size);
    return true;
}

bool vv_os_pid(word *id) {
    *id = (word)getpid();
    return true;
}

bool vv_os_change_path(const uint8_t *src, size_t size, word op, word *error) {
    char *path = cstring(src, size, error);
    if (!path) return false;
    int status = op == 0 ? mkdir(path, 0777) : op == 1 ? rmdir(path) : unlink(path);
    bool ok = status == 0 || failed(error, errno);
    free(path);
    return ok;
}

bool vv_os_rename(const uint8_t *src, size_t size, const uint8_t *dst, size_t len, word *error) {
    char *from = cstring(src, size, error);
    if (!from) return false;
    char *to = cstring(dst, len, error);
    bool ok = to && (rename(from, to) == 0 || failed(error, errno));
    free(to);
    free(from);
    return ok;
}

bool vv_os_stat(const uint8_t *src, size_t len, word *kind, word *size, word *error) {
    char *path = cstring(src, len, error);
    if (!path) return false;
    struct stat info;
    bool ok = stat(path, &info) == 0 || failed(error, errno);
    free(path);
    if (!ok) return false;
    *size = (word)info.st_size;
    *kind = S_ISREG(info.st_mode) ? 1 : S_ISDIR(info.st_mode) ? 2 : 0;
    return true;
}

static int spawn(pid_t *pid, char *file, char **argv) {
    posix_spawnattr_t attr;
    int rc = posix_spawnattr_init(&attr);
    if (rc) return rc;
    sigset_t signals;
    sigemptyset(&signals);
    sigaddset(&signals, SIGPIPE);
    posix_spawnattr_setsigdefault(&attr, &signals);
    short flags = POSIX_SPAWN_SETSIGDEF;
    posix_spawn_file_actions_t actions;
    rc = posix_spawn_file_actions_init(&actions);
    if (!rc) {
#ifdef __APPLE__
        // A competing accept() can precede its F_SETFD on macOS.
        flags |= POSIX_SPAWN_CLOEXEC_DEFAULT;
        for (int fd = 0; !rc && fd <= 2; ++fd)
            if (fcntl(fd, F_GETFD) == 0) rc = posix_spawn_file_actions_addinherit_np(&actions, fd);
#endif
        if (!rc) rc = posix_spawnattr_setflags(&attr, flags);
        if (!rc) rc = posix_spawnp(pid, file, &actions, &attr, argv, environ);
        posix_spawn_file_actions_destroy(&actions);
    }
    posix_spawnattr_destroy(&attr);
    return rc;
}

bool vv_os_spawn(const uint8_t *src, size_t size, const uint8_t *args, size_t len,
                 word count, word *child, word *error) {
    char *file = cstring(src, size, error);
    if (!file) return false;
    // os_spawn supplies count strings terminated by NUL, including empty args.
    char **argv = calloc(count + 2, sizeof *argv);
    if (!argv) {
        free(file);
        return failed(error, ENOMEM);
    }
    argv[0] = file;
    for (size_t at = 0, i = 1; at < len; ++i) {
        argv[i] = (char *)args + at;
        at += strlen(argv[i]) + 1;
    }
    pid_t pid;
    int rc = spawn(&pid, file, argv);
    free(argv);
    free(file);
    if (rc) return failed(error, rc);
    *child = (word)pid;
    return true;
}

bool vv_os_wait_child(word pid, word *code, word *term, word *error) {
    int status;
    pid_t rc;
    do rc = waitpid((pid_t)pid, &status, 0); while (rc < 0 && errno == EINTR);
    if (rc < 0) return failed(error, errno);
    *code = WIFEXITED(status) ? WEXITSTATUS(status) : 0;
    *term = WIFSIGNALED(status) ? WTERMSIG(status) : 0;
    return true;
}

bool vv_os_terminate(word pid, word *error) {
    return kill((pid_t)pid, SIGTERM) == 0 || failed(error, errno);
}
