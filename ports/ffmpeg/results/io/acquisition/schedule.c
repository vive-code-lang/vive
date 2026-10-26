/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* macOS-only test schedule. The hooks call the real OS functions. */
#define _DARWIN_C_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static const char *mode, *watch, *replacement;
static int moved, waiting, observed;

static void signal_seen(int sig) { (void)sig; }

__attribute__((constructor)) static void setup(void)
{
    mode = getenv("VIVE_IO_SCHEDULE");
    watch = getenv("VIVE_IO_WATCH");
    replacement = getenv("VIVE_IO_REPLACEMENT");
    if (mode && !strcmp(mode, "read")) {
        struct sigaction handler = {0};
        handler.sa_handler = signal_seen;  /* no SA_RESTART */
        sigemptyset(&handler.sa_mask);
        sigaction(SIGUSR1, &handler, NULL);
    }
}

static void swap_after_open(const char *kind, const char *path, int fd)
{
    if (!mode || strcmp(mode, kind) || moved || fd < 0 || strcmp(path, watch)) return;
    int saved = errno;
    struct stat found;
    if (!fstat(fd, &found) && !rename(replacement, watch)) {
        moved = 1;
        dprintf(2, "IO_OPEN %ju %ju\n", (uintmax_t)found.st_dev, (uintmax_t)found.st_ino);
    }
    errno = saved;
}

static int test_open(const char *path, int flags, ...)
{
    mode_t permissions = 0;
    if (flags & O_CREAT) {
        va_list args; va_start(args, flags); permissions = (mode_t)va_arg(args, int); va_end(args);
    }
    int fd = flags & O_CREAT ? open(path, flags, permissions) : open(path, flags);
    if ((flags & O_ACCMODE) == O_RDONLY) swap_after_open("input", path, fd);
    return fd;
}

static int test_openat(int dir, const char *path, int flags, ...)
{
    mode_t permissions = 0;
    if (flags & O_CREAT) {
        va_list args; va_start(args, flags); permissions = (mode_t)va_arg(args, int); va_end(args);
    }
    int fd = flags & O_CREAT ? openat(dir, path, flags, permissions) : openat(dir, path, flags);
    if (flags & O_DIRECTORY) swap_after_open("parent", path, fd);
    return fd;
}

static int test_unlink(const char *path)
{
    if (mode && !strcmp(mode, "unlink") && !strcmp(path, watch) && !rename(replacement, path))
        dprintf(2, "IO_REPLACED_BEFORE_UNLINK\n");
    return unlink(path);
}

static ssize_t test_read(int fd, void *buf, size_t len)
{
    struct stat src, here;
    int matched = mode && !strcmp(mode, "read") && !fstat(0, &src) && !fstat(fd, &here) &&
                  S_ISFIFO(src.st_mode) && src.st_dev == here.st_dev && src.st_ino == here.st_ino;
    if (matched && !waiting) { waiting = 1; dprintf(2, "IO_WAITING\n"); }
    ssize_t count = read(fd, buf, len);
    int saved = errno;
    if (matched && !observed && count < 0 && (saved == EINTR || saved == EAGAIN)) {
        observed = 1;
        dprintf(2, "IO_%s\n", saved == EINTR ? "EINTR" : "EAGAIN");
    }
    errno = saved;
    return count;
}

#define HOOK(original) \
    __attribute__((used, section("__DATA,__interpose"))) \
    static const struct { const void *test, *real; } hook_##original = {test_##original, original};
HOOK(open)
HOOK(openat)
HOOK(unlink)
HOOK(read)
