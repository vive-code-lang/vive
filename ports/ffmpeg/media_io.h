/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MEDIA_IO_H
#define VIVE_FFMPEG_MEDIA_IO_H

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <libavformat/avio.h>

static inline const char *vive_media_path(const char *url)
{
    return !strncmp(url, "file:", 5) ? url + 5 : url;
}

static inline bool vive_media_stdout(const char *url)
{
    return !strcmp(url, "-") || !strcmp(url, "pipe:1");
}

static inline int vive_media_input_stat(const char *input, struct stat *st)
{
    if (!strcmp(input, "-")) return fstat(STDIN_FILENO, st);
    if (strncmp(input, "pipe:", 5)) {
        /* On Darwin stat("/dev/stdin") identifies a devfs node. Opening it
           resolves the underlying file, including through another symlink. */
        int fd = open(vive_media_path(input), O_RDONLY | O_NONBLOCK | O_NOCTTY);
        if (fd < 0) return -1;
        int rc = fstat(fd, st);
        int saved = errno;
        if (close(fd) < 0 && !rc) return -1;
        if (rc < 0) errno = saved;
        return rc;
    }
    const char *number = input + 5;
    if (!*number) return fstat(STDIN_FILENO, st);
    char *end;
    errno = 0;
    long fd = strtol(number, &end, 10);
    if (errno || *end || fd < 0 || fd > INT_MAX) {
        errno = EINVAL;
        return -1;
    }
    return fstat((int)fd, st);
}

/* Compare the opened output descriptor before truncating it. A pipe URL can
   name a regular file descriptor inherited from the process that launched us. */
static inline int vive_open_media_output(const char *input, const char *output, bool overwrite)
{
    struct stat src, dst;
    if (vive_media_input_stat(input, &src) < 0) return -1;
    bool pipe = vive_media_stdout(output);
    if (!pipe) {
        const char *protocol = avio_find_protocol_name(output);
        if (!protocol || strcmp(protocol, "file")) {
            errno = EPROTONOSUPPORT;
            return -1;
        }
    }
    int fd = pipe ? dup(STDOUT_FILENO) : open(vive_media_path(output), O_WRONLY | O_CREAT |
                                               (overwrite ? 0 : O_EXCL), 0666);
    if (fd < 0) return -1;
    int rc = fstat(fd, &dst);
    if (!rc && src.st_dev == dst.st_dev && src.st_ino == dst.st_ino) {
        errno = EINVAL;
        rc = -1;
    }
    if (!rc && !pipe && overwrite && S_ISREG(dst.st_mode)) rc = ftruncate(fd, 0);
    if (!rc) return fd;
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
}

#endif
