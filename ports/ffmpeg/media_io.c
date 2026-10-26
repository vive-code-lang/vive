/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "media_io.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <libavutil/opt.h>

/* image2 may choose a sequence or a literal file with a '%' in its name.
   Keep its resolved mode and extent without borrowing the format context. */
int vive_image_inputs(AVFormatContext *ctx, struct ViveImageInputs *images)
{
    *images = (struct ViveImageInputs){0};
    if (ctx->iformat != av_find_input_format("image2")) return 0;
    images->split_planes = av_match_ext(ctx->url, "y") != 0;
    int64_t mode, start, search;
    const AVOption *sequence = av_opt_find(ctx->priv_data, "sequence", "pattern_type", 0, 0);
    if (!sequence || av_opt_get_int(ctx->priv_data, "pattern_type", 0, &mode) < 0) return AVERROR(EINVAL);
    if (mode != sequence->default_val.i64) return 0;
    if (av_opt_get_int(ctx->priv_data, "start_number", 0, &start) < 0 ||
        av_opt_get_int(ctx->priv_data, "start_number_range", 0, &search) < 0) return AVERROR(EINVAL);
    char member[PATH_MAX];
    for (int64_t n = start; n < start + search && n <= INT_MAX; ++n) {
        if (av_get_frame_filename2(member, sizeof member, ctx->url, (int)n, 0) < 0) return AVERROR(ENAMETOOLONG);
        if (avio_check(member, AVIO_FLAG_READ) > 0) {
            int64_t count = ctx->streams[0]->duration;
            if (count < 1 || count - 1 > INT_MAX - n) return AVERROR(EINVAL);
            images->first = (int)n;
            images->count = count;
            return 0;
        }
    }
    return AVERROR(ENOENT);
}

static const char *vive_media_path(const char *url)
{
    return !strncmp(url, "file:", 5) ? url + 5 : url;
}

bool vive_media_stdout(const char *url)
{
    return !strcmp(url, "-") || !strcmp(url, "pipe:1");
}

static int vive_media_input_stat(const char *input, struct stat *st)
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

static int vive_distinct_input(const char *input, const struct stat *dst)
{
    struct stat src;
    if (vive_media_input_stat(input, &src) < 0) return -1;
    if (src.st_dev != dst->st_dev || src.st_ino != dst->st_ino) return 0;
    errno = EINVAL;
    return -1;
}

static int vive_check_media_inputs(const char *input, const struct ViveImageInputs *images,
                                          const struct stat *dst)
{
    if (!images || (!images->count && !images->split_planes)) return vive_distinct_input(input, dst);
    /* Numbered images are stored in files. A real pipe has no file to overwrite. */
    if (!S_ISREG(dst->st_mode)) return 0;
    char member[PATH_MAX];
    for (int64_t i = 0; i < (images->count ? images->count : 1); ++i) {
        if (images->count) {
            if (av_get_frame_filename2(member, sizeof member, input, images->first + i, 0) < 0) {
                errno = ENAMETOOLONG;
                return -1;
            }
        } else {
            if (strlen(input) >= sizeof member) { errno = ENAMETOOLONG; return -1; }
            strcpy(member, input);
        }
        if (vive_distinct_input(member, dst) < 0 && (!images->count || errno != ENOENT)) return -1;
        if (images->split_planes) {
            char *suffix = member + strlen(member) - 1;
            for (char plane = 'U'; plane <= 'V'; ++plane) {
                *suffix = plane;
                if (vive_distinct_input(member, dst) < 0 && errno != ENOENT) return -1;
            }
        }
    }
    return 0;
}

/* Compare the opened output descriptor before truncating it. A pipe URL can
   name a regular file descriptor inherited from the process that launched us. */
int vive_open_media_output(const char *input, const char *output, bool overwrite,
                           const struct ViveImageInputs *images)
{
    struct stat dst;
    bool pipe = vive_media_stdout(output);
    bool created = false;
    const char *path = vive_media_path(output);
    int fd;
    if (pipe) {
        fd = dup(STDOUT_FILENO);
    } else {
        const char *protocol = avio_find_protocol_name(output);
        if (!protocol || strcmp(protocol, "file")) {
            errno = EPROTONOSUPPORT;
            return -1;
        }
        fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0666);
        created = fd >= 0;
        if (!created && errno == EEXIST && overwrite) fd = open(path, O_WRONLY);
    }
    if (fd < 0) return -1;
    int rc = fstat(fd, &dst);
    if (!rc) rc = vive_check_media_inputs(input, images, &dst);
    if (!rc && !pipe && !created && overwrite && S_ISREG(dst.st_mode)) rc = ftruncate(fd, 0);
    if (!rc) return fd;
    int saved = errno;
    if (created) {
        /* A previously missing member of a numbered sequence can become an
           alias when this open creates it. Restore that hole on refusal. */
        struct stat named;
        if (!fstat(fd, &dst) && !lstat(path, &named) && !named.st_size &&
            named.st_dev == dst.st_dev && named.st_ino == dst.st_ino) unlink(path);
    }
    close(fd);
    errno = saved;
    return -1;
}
