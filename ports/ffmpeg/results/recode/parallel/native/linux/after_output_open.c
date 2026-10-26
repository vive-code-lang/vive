#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>

/* Return the real fd unchanged after scheduling a directory-entry replacement.
   Match by inode so openat with a held directory works as well as an absolute path. */
static int after_output(int fd, int flags) {
    static int scheduled;
    const char *watched = getenv("VIVE_WITNESS_OUTPUT");
    if (fd < 0 || (flags & O_ACCMODE) == O_RDONLY || scheduled || !watched) return fd;
    int saved = errno;
    struct stat held, before, after;
    if (fstat(fd, &held) || stat(watched, &before) || held.st_dev != before.st_dev || held.st_ino != before.st_ino) {
        errno = saved;
        return fd;
    }
    scheduled = 1;
    const char *replacement = getenv("VIVE_WITNESS_REPLACEMENT");
    if ((replacement && rename(replacement, watched)) || stat(watched, &after)) {
        perror("witness"); _exit(121);
    }
    dprintf(STDERR_FILENO, "OUTPUT_OPEN fd=%d held=%ju named=%ju bytes=%jd\n", fd,
            (uintmax_t)held.st_ino, (uintmax_t)after.st_ino, (intmax_t)held.st_size);
    errno = saved;
    return fd;
}

#define MODE(args, flags, mode) do { \
    if ((flags & O_CREAT) || (flags & O_TMPFILE) == O_TMPFILE) { \
        va_start(args, flags); mode = va_arg(args, mode_t); va_end(args); \
    } \
} while (0)

#define WRAP_OPENAT(name) \
    int name(int dir, const char *path, int flags, ...) { \
        int (*real)(int, const char *, int, ...) = dlsym(RTLD_NEXT, #name); \
        va_list args; mode_t mode = 0; MODE(args, flags, mode); \
        return after_output(real(dir, path, flags, mode), flags); \
    }

#define WRAP_OPEN(name) \
    int name(const char *path, int flags, ...) { \
        int (*real)(const char *, int, ...) = dlsym(RTLD_NEXT, #name); \
        va_list args; mode_t mode = 0; MODE(args, flags, mode); \
        return after_output(real(path, flags, mode), flags); \
    }

WRAP_OPEN(open)
WRAP_OPEN(open64)
WRAP_OPENAT(openat)
WRAP_OPENAT(openat64)
