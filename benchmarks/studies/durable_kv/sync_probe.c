// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Loaded only for the fsync error test, never for the timed runs.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif

static int probe(int fd) {
    struct stat s;
    if (fstat(fd, &s) < 0) return -1;
    char event = S_ISDIR(s.st_mode) ? 'D' : 'F';
    if (access(getenv("KV_FAIL"), F_OK) == 0) {
        event = '!';
    } else {
#ifdef __linux__
        if (syscall(SYS_fsync, fd) < 0) return -1;
#else
        if (fsync(fd) < 0) return -1;
#endif
    }
    int log = open(getenv("KV_EVENTS"), O_WRONLY | O_CREAT | O_APPEND, 0600);
    if (log < 0) return -1;
    ssize_t n = write(log, &event, 1);
    close(log);
    if (n != 1 || event == '!') {
        errno = EIO;
        return -1;
    }
    return 0;
}

#ifdef __APPLE__
__attribute__((used, section("__DATA,__interpose")))
static const struct { int (*replacement)(int), (*original)(int); } hook = {probe, fsync};
#else
int fsync(int fd) { return probe(fd); }
#endif
