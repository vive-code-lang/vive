/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "media_io.h"
#include "standalone/input.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <unistd.h>
#include <libavutil/opt.h>
#include <libavutil/mem.h>
#ifdef VIVE_PARALLEL_RECODE
#include "recode/parallel.h"
#endif

struct ImageDestination;
struct ImageMember {
    const char *pattern;
    const struct ImageDestination *dest;
    char name[PATH_MAX];
};

bool vive_ff_image_sequence(uint64_t job, uint64_t start, uint64_t search, uint64_t duration,
                            uint64_t *status, uint64_t *first);
bool vive_ff_image_members(uint64_t job, uint64_t first, uint64_t count, uint64_t split_planes);

bool ff_cli_image_filename(uint64_t job, uint64_t number, uint64_t numbered)
{
    struct ImageMember *path = (struct ImageMember *)(uintptr_t)job;
    if (numbered) {
        if (av_get_frame_filename2(path->name, sizeof path->name, path->pattern, (int)number, 0) == 0)
            return true;
    } else if (strlen(path->pattern) < sizeof path->name) {
        strcpy(path->name, path->pattern);
        return true;
    }
    errno = ENAMETOOLONG;
    return false;
}

bool ff_cli_image_readable(uint64_t job, uint64_t *found)
{
    const struct ImageMember *path = (const struct ImageMember *)(uintptr_t)job;
    *found = avio_check(path->name, AVIO_FLAG_READ) > 0;
    return true;
}

/* image2 may choose a sequence or a literal file with a '%' in its name.
   Keep its resolved mode and extent without borrowing the format context. */
static int image_inputs(AVFormatContext *ctx, struct ViveImageInputs *images)
{
    *images = (struct ViveImageInputs){0};
    if (ctx->iformat != av_find_input_format("image2")) return 0;
    images->image2 = true;
    images->split_planes = av_match_ext(ctx->url, "y") != 0;
    int64_t mode, start, search;
    const AVOption *sequence = av_opt_find(ctx->priv_data, "sequence", "pattern_type", 0, 0);
    if (!sequence || av_opt_get_int(ctx->priv_data, "pattern_type", 0, &mode) < 0) return AVERROR(EINVAL);
    if (mode != sequence->default_val.i64) return 0;
    if (av_opt_get_int(ctx->priv_data, "start_number", 0, &start) < 0 ||
        av_opt_get_int(ctx->priv_data, "start_number_range", 0, &search) < 0) return AVERROR(EINVAL);
    struct ImageMember path = {.pattern = ctx->url};
    uint64_t status, first;
    int64_t duration = ctx->streams[0]->duration;
    if (!vive_ff_image_sequence((uintptr_t)&path, start, search, duration, &status, &first))
        return AVERROR(errno);
    if (status == 1) return AVERROR(ENOENT);
    if (status == 2) return AVERROR(EINVAL);
    images->first = (int)first;
    images->count = duration;
    return 0;
}

static const char *vive_media_path(const char *url)
{
    return !strncmp(url, "file:", 5) ? url + 5 : url;
}

bool vive_media_stdout(const char *url)
{
    return !strcmp(url, "-") || !strcmp(url, "pipe:1");
}

static int pipe_source_fd(const char *url)
{
    const char *number = url + 5;
    if (!*number) return STDIN_FILENO;
    char *end;
    errno = 0;
    long fd = strtol(number, &end, 10);
    if (errno || *end || fd < 0 || fd > INT_MAX) {
        errno = EINVAL;
        return -1;
    }
    return (int)fd;
}

static struct ViveFileIdentity identity(const struct stat *st)
{
    return (struct ViveFileIdentity){st->st_dev, st->st_ino};
}

static bool same_file(struct ViveFileIdentity a, struct ViveFileIdentity b)
{
    return a.device == b.device && a.inode == b.inode;
}

static int read_replay(void *opaque, uint8_t *buffer, int size)
{
    struct ViveMediaInput *input = opaque;
    if (input->prefix == EOF) return avio_read_partial(input->replay_source, buffer, size);
    buffer[0] = (uint8_t)input->prefix;
    input->prefix = EOF;
    return 1;
}

/* Only a pipe inspected during command selection needs this reader. Keep the
   original AVIO source so its short reads, cancellation and close still apply. */
static int replay_stdin(AVFormatContext *ctx, struct ViveMediaInput *input, AVIOContext **pb)
{
    int byte = ff_cli_take_stdin_prefix();
    if (byte == EOF) return 0;
    int size = (*pb)->buffer_size;
    uint8_t *buffer = av_malloc(size);
    if (!buffer) return AVERROR(ENOMEM);
    AVIOContext *replay = avio_alloc_context(buffer, size, 0, input, read_replay, NULL, NULL);
    if (!replay) { av_free(buffer); return AVERROR(ENOMEM); }
    input->prefix = byte;
    input->replay_source = *pb;
    *pb = input->replay = replay;
    ctx->flags |= AVFMT_FLAG_CUSTOM_IO;
    return 0;
}

/* The demuxer requests the original URL (or a named image member). Bind
   the identity to the very descriptor handed to FFmpeg's fd/pipe protocol. */
static int open_input_io(AVFormatContext *ctx, AVIOContext **pb, const char *url,
                         int flags, AVDictionary **options)
{
    struct ViveMediaInput *input = ctx->opaque;
    bool pipe = !strncmp(url, "pipe:", 5);
    int fd, original = -1;
    *pb = NULL;
    if (flags & AVIO_FLAG_WRITE) return AVERROR(EACCES);
    if (pipe) {
        original = pipe_source_fd(url);
        if (original < 0) return AVERROR(errno);
        fd = dup(original);
    } else {
        const char *protocol = avio_find_protocol_name(url);
        if (!protocol || strcmp(protocol, "file")) return AVERROR_PROTOCOL_NOT_FOUND;
        fd = open(vive_media_path(url), O_RDONLY | O_NOCTTY | O_CLOEXEC);
    }
    if (fd < 0) return AVERROR(errno);

    struct stat st;
    int rc = fstat(fd, &st) < 0 ? AVERROR(errno) : 0;
    if (rc >= 0 && input->output_open && same_file(identity(&st), input->output))
        rc = AVERROR(EINVAL);
    AVDictionary *local = NULL;
    if (!options) options = &local;
    if (rc >= 0) rc = av_dict_set_int(options, "fd", fd, 0);
    if (rc >= 0) rc = av_dict_set(options, "protocol_whitelist", pipe ? "pipe" : "fd", 0);
    if (rc >= 0) rc = avio_open2(pb, pipe ? "pipe:0" : "fd:", flags, &ctx->interrupt_callback, options);
#ifdef VIVE_PARALLEL_RECODE
    if (rc >= 0) vp_watch_pipe(*pb);
#endif
    av_dict_free(&local);
    if (close(fd) < 0 && rc >= 0) rc = AVERROR(errno);
    if (rc >= 0 && !pipe) (*pb)->seekable = S_ISFIFO(st.st_mode) ? 0 : AVIO_SEEKABLE_NORMAL;
    if (rc >= 0 && !input->output_open) {
        size_t bytes = ((size_t)input->count + 1) * sizeof(*input->opened);
        struct ViveFileIdentity *opened = av_fast_realloc(input->opened, &input->capacity, bytes);
        if (!opened) rc = AVERROR(ENOMEM);
        else {
            input->opened = opened;
            input->opened[input->count++] = identity(&st);
        }
    }
    if (rc >= 0 && original == STDIN_FILENO) rc = replay_stdin(ctx, input, pb);
    if (rc < 0) avio_closep(pb);
    return rc;
}

static void release_input(struct ViveMediaInput *input)
{
    if (input->replay) {
        av_freep(&input->replay->buffer);
        avio_context_free(&input->replay);
        avio_closep(&input->replay_source);
    }
    av_freep(&input->opened);
    input->active = NULL;
    input->capacity = input->count = 0;
    input->images = (struct ViveImageInputs){0};
}

void vive_close_media_input(AVFormatContext **ctx)
{
    if (!*ctx) return;
    struct ViveMediaInput *input = (*ctx)->opaque;
    avformat_close_input(ctx);
    release_input(input);
}

int vive_open_media_input(AVFormatContext **ctx, struct ViveMediaInput *input,
                          const char *url, const AVInputFormat *format)
{
    if (input->active || input->input_claimed) return AVERROR(EBUSY);
    if (!url) return AVERROR(EINVAL);
    *ctx = avformat_alloc_context();
    if (!*ctx) return AVERROR(ENOMEM);
    input->active = *ctx;
    (*ctx)->opaque = input;
    (*ctx)->io_open = open_input_io;
    AVDictionary *options = NULL;
    int rc = av_dict_set(&options, "protocol_whitelist", "file,pipe", 0);
    if (rc >= 0) rc = avformat_open_input(ctx, url, format, &options);
    av_dict_free(&options);
    if (rc >= 0) rc = image_inputs(*ctx, &input->images);
    if (rc < 0) {
        /* avformat_open_input may already have freed the format context. */
        avformat_close_input(ctx);
        release_input(input);
    } else {
        /* An encoder may outlive its source. Its job cannot acquire a replacement. */
        input->input_claimed = true;
    }
    return rc;
}

static int distinct_image(const char *member, const struct stat *dst)
{
    int fd = open(vive_media_path(member), O_RDONLY | O_NONBLOCK | O_NOCTTY | O_CLOEXEC);
    if (fd < 0) return -1;
    struct stat src;
    int rc = fstat(fd, &src);
    int saved = errno;
    if (close(fd) < 0 && !rc) return -1;
    if (rc < 0) { errno = saved; return -1; }
    if (!same_file(identity(&src), identity(dst))) return 0;
    errno = EINVAL;
    return -1;
}

/* Bind the directory used by openat. A symlink to the directory is a valid
   spelling of the same prospective entry. */
static int open_parent_at(int base, const char *path, const char **name)
{
    char parent[PATH_MAX];
    const char *slash = strrchr(path, '/');
    *name = slash ? slash + 1 : path;
    if (!**name) { errno = EISDIR; return -1; }
    size_t n = slash ? (size_t)(slash - path) : 0;
    if (n >= sizeof parent) { errno = ENAMETOOLONG; return -1; }
    if (n) { memcpy(parent, path, n); parent[n] = 0; }
    else strcpy(parent, slash ? "/" : ".");
#ifdef O_SEARCH
    return openat(base, parent, O_SEARCH | O_DIRECTORY | O_CLOEXEC);
#elif defined(O_PATH)
    return openat(base, parent, O_PATH | O_DIRECTORY | O_CLOEXEC);
#else
    return openat(base, parent, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
#endif
}

/* For an absent name there is no inode yet. A case-folding or normalizing
   filesystem can equate different spellings: treat ambiguous prefixes as
   prospective aliases when their trailing ASCII characters can agree. */
static const char *ascii_tail(const char *name)
{
    const char *tail = name;
    for (; *name; ++name) if ((unsigned char)*name >= 128) tail = name + 1;
    return tail;
}

static bool possible_name(const char *a, const char *b)
{
    const char *ta = ascii_tail(a), *tb = ascii_tail(b);
    if (ta == a && tb == b) return !strcasecmp(a, b);
    size_t na = strlen(ta), nb = strlen(tb), common = na < nb ? na : nb;
    return !strcasecmp(ta + na - common, tb + nb - common);
}

struct ImageDestination {
    const struct stat *file;
    const char *name;
    struct ViveFileIdentity parent;
};

/* A dangling numbered member can pass through several symlinks before
   reaching the nonexistent slot. Resolve relative links from the directory
   that contains each link. Existing members are checked by inode when the
   destination is opened; a new inode cannot already be one of them. */
static int check_image(const char *member, const struct ImageDestination *dest)
{
    if (dest->file) return distinct_image(member, dest->file);
    const char *leaf;
    int dir = open_parent_at(AT_FDCWD, vive_media_path(member), &leaf);
    if (dir < 0) return -1;
    char links[2][PATH_MAX];
    int rc = -1;
    for (unsigned i = 0; ; ++i) {
        struct stat st;
        if (!fstatat(dir, leaf, &st, 0)) { rc = 0; break; }
        if (errno != ENOENT) break;
        char *next = links[i % 2];
        ssize_t n = readlinkat(dir, leaf, next, PATH_MAX);
        if (n < 0) {
            if (errno == EINVAL) { rc = 0; break; } /* concurrently replaced with a file */
            if (errno != ENOENT) break;
            if (!possible_name(leaf, dest->name)) { rc = 0; break; }
            if (fstat(dir, &st) < 0) break;
            if (!same_file(identity(&st), dest->parent)) { rc = 0; break; }
            errno = EINVAL;
            break;
        }
        if (i >= 40) { errno = ELOOP; break; }
        if (n == PATH_MAX) { errno = ENAMETOOLONG; break; }
        next[n] = 0;
        int next_dir = open_parent_at(dir, next, &leaf);
        if (next_dir < 0) break;
        close(dir);
        dir = next_dir;
    }
    int saved = errno;
    close(dir);
    errno = saved;
    return rc;
}

bool ff_cli_image_inspect(uint64_t job, uint64_t plane, uint64_t *absent)
{
    struct ImageMember *path = (struct ImageMember *)(uintptr_t)job;
    if (plane) path->name[strlen(path->name) - 1] = (char)plane;
    if (check_image(path->name, path->dest) == 0) {
        *absent = 0;
        return true;
    }
    *absent = errno == ENOENT;
    return *absent;
}

static int check_image_members(const char *input, const struct ViveImageInputs *images,
                               const struct ImageDestination *dest)
{
    struct ImageMember path = {.pattern = input, .dest = dest};
    return vive_ff_image_members((uintptr_t)&path, images->first, images->count, images->split_planes) ? 0 : -1;
}

static int open_named_output(const char *input, const char *path, bool overwrite,
                             const struct ViveImageInputs *images, bool *created)
{
    int dir = AT_FDCWD, fd = -1;
    const char *name = path;
    if (images->image2) {
        dir = open_parent_at(AT_FDCWD, path, &name);
        if (dir < 0) return -1;
    }
    /* Opening an existing entry may follow a symlink, but never creates its
       target. Missing image names are excluded before any creation. */
    if (overwrite) {
        fd = openat(dir, name, O_WRONLY | O_CLOEXEC);
        if (fd >= 0 || errno != ENOENT) goto done;
    }
    if (images->image2) {
        struct stat parent;
        if (fstat(dir, &parent) < 0) goto done;
        struct ImageDestination dest = {.name = name, .parent = identity(&parent)};
        if (check_image_members(input, images, &dest) < 0) goto done;
    }
    fd = openat(dir, name, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
    *created = fd >= 0;
    if (fd < 0 && errno == EEXIST && overwrite) fd = openat(dir, name, O_WRONLY | O_CLOEXEC);
done:
    if (dir != AT_FDCWD) { int saved = errno; close(dir); errno = saved; }
    return fd;
}

int vive_open_media_output(const char *input, const char *output, bool overwrite,
                           struct ViveMediaInput *source)
{
    if (!source->active || source->output_open) {
        errno = EBUSY;
        return -1;
    }
    bool pipe = vive_media_stdout(output), created = false;
    int fd;
    if (pipe) fd = dup(STDOUT_FILENO);
    else {
        const char *protocol = avio_find_protocol_name(output);
        if (!protocol || strcmp(protocol, "file")) { errno = EPROTONOSUPPORT; return -1; }
        fd = open_named_output(input, vive_media_path(output), overwrite, &source->images, &created);
    }
    if (fd < 0) return -1;
    struct stat st;
    int rc = fstat(fd, &st);
    if (!rc) {
        for (unsigned i = 0; i < source->count; ++i) {
            if (same_file(source->opened[i], identity(&st))) { errno = EINVAL; rc = -1; break; }
        }
    }
    if (!rc && source->images.image2 && S_ISREG(st.st_mode)) {
        struct ImageDestination dest = {.file = &st};
        rc = check_image_members(input, &source->images, &dest);
    }
    if (!rc && !pipe && !created && overwrite && S_ISREG(st.st_mode)) rc = ftruncate(fd, 0);
    if (!rc) {
        source->output = identity(&st);
        source->output_open = true;
        av_freep(&source->opened);
        source->capacity = source->count = 0;
        return fd;
    }
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
}
