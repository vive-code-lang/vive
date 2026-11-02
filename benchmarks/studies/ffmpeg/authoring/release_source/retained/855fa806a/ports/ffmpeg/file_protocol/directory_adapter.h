/* Included by libavformat/file.c. SPDX-License-Identifier: LGPL-2.1-or-later */
#include "directory.h"

typedef struct ViveDirectoryCall {
    const char *path;
    AVIODirEntry **out;
#if HAVE_LSTAT
    const struct dirent *name;
    struct stat metadata;
#endif
} ViveDirectoryCall;

bool ff_vive_dir_open(uint64_t host, uint64_t *dir, uint64_t *status)
{
#if HAVE_LSTAT
    ViveDirectoryCall *call = (ViveDirectoryCall *)(uintptr_t)host;
    DIR *opened = opendir(call->path);
    *dir = (uintptr_t)opened;
    *status = opened ? 0 : AVERROR(errno);
#else
    *dir = 0;
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_dir_close(uint64_t dir)
{
#if HAVE_LSTAT
    closedir((DIR *)(uintptr_t)dir);
#endif
    return true;
}

bool ff_vive_dir_alloc(uint64_t *entry)
{
    *entry = (uintptr_t)ff_alloc_dir_entry();
    return true;
}

bool ff_vive_dir_free(uint64_t entry)
{
    av_free((void *)(uintptr_t)entry);
    return true;
}

bool ff_vive_dir_name(uint64_t host, uint64_t dir, uint64_t *present, uint64_t *length,
                      uint64_t *prefix, uint64_t *status)
{
    *present = *length = *prefix = 0;
#if HAVE_LSTAT
    ViveDirectoryCall *call = (ViveDirectoryCall *)(uintptr_t)host;
    errno = 0;
    call->name = readdir((DIR *)(uintptr_t)dir);
    *status = call->name ? 0 : AVERROR(errno);
    if (call->name) {
        const uint8_t *name = (const uint8_t *)call->name->d_name;
        *present = 1;
        *length = strlen((const char *)name);
        *prefix = *length > 1 ? name[0] | (unsigned)name[1] << 8 : name[0];
    }
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_dir_stat(uint64_t host, uint64_t *present, uint64_t *kind, uint64_t *mode,
                      uint64_t *modified, uint64_t *accessed, uint64_t *changed)
{
    *present = *kind = *mode = *modified = *accessed = *changed = 0;
#if HAVE_LSTAT
    ViveDirectoryCall *call = (ViveDirectoryCall *)(uintptr_t)host;
    char *joined = av_append_path_component(call->path, call->name->d_name);
    if (joined && !lstat(joined, &call->metadata)) {
        const struct stat *st = &call->metadata;
        *present = 1;
        *mode = st->st_mode;
        *kind = S_ISDIR(*mode) ? 1 : S_ISFIFO(*mode) ? 2 : S_ISCHR(*mode) ? 3 :
                S_ISBLK(*mode) ? 4 : S_ISLNK(*mode) ? 5 : S_ISSOCK(*mode) ? 6 : S_ISREG(*mode) ? 7 : 0;
        *modified = st->st_mtime;
        *accessed = st->st_atime;
        *changed = st->st_ctime;
    }
    av_free(joined);
#endif
    return true;
}

bool ff_vive_dir_meta(uint64_t host, uint64_t entry, uint64_t kind, uint64_t mode,
                      uint64_t modified, uint64_t accessed, uint64_t changed)
{
#if HAVE_LSTAT
    const ViveDirectoryCall *call = (const ViveDirectoryCall *)(uintptr_t)host;
    AVIODirEntry *e = (AVIODirEntry *)(uintptr_t)entry;
    e->type = kind;
    e->filemode = mode;
    e->modification_timestamp = (int64_t)modified;
    e->access_timestamp = (int64_t)accessed;
    e->status_change_timestamp = (int64_t)changed;
    e->group_id = call->metadata.st_gid;
    e->user_id = call->metadata.st_uid;
    e->size = call->metadata.st_size;
#endif
    return true;
}

bool ff_vive_dir_give(uint64_t host, uint64_t entry)
{
#if HAVE_LSTAT
    ViveDirectoryCall *call = (ViveDirectoryCall *)(uintptr_t)host;
    AVIODirEntry *e = (AVIODirEntry *)(uintptr_t)entry;
    e->name = av_strdup(call->name->d_name);
    *call->out = e;
    return true;
#else
    return false;
#endif
}

bool ff_vive_dir_remove(uint64_t host, uint64_t offset, uint64_t unlink_file, uint64_t *status)
{
#if HAVE_UNISTD_H
    const char *path = (const char *)(uintptr_t)host + offset;
    int ret = unlink_file ? unlink(path) : rmdir(path);
    *status = ret < 0 ? AVERROR(errno) : ret;
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_dir_rename(uint64_t src, uint64_t from, uint64_t dst, uint64_t to, uint64_t *status)
{
    int ret = rename((const char *)(uintptr_t)src + from, (const char *)(uintptr_t)dst + to);
    *status = ret < 0 ? AVERROR(errno) : 0;
    return true;
}

static int vive_file_open_dir(URLContext *h)
{
    FileContext *c = h->priv_data;
    ViveDirectoryCall call = { .path = h->filename };
    uint64_t status;
    return vive_protocol_dir_open(c->vive_dir_owner, sizeof(c->vive_dir_owner), (uintptr_t)&call, &status)
        ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static int vive_file_read_dir(URLContext *h, AVIODirEntry **next)
{
#if HAVE_LSTAT
    const FileContext *c = h->priv_data;
    ViveDirectoryCall call = { .path = h->filename, .out = next };
    uint64_t status;
    *next = NULL;
    return vive_protocol_dir_read(c->vive_dir_owner, sizeof(c->vive_dir_owner), (uintptr_t)&call,
                                  AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
#else
    return AVERROR(ENOSYS);
#endif
}

static int vive_file_close_dir(URLContext *h)
{
#if HAVE_LSTAT
    FileContext *c = h->priv_data;
    uint64_t status;
    if (!vive_protocol_dir_close(c->vive_dir_owner, sizeof(c->vive_dir_owner), &status))
        return AVERROR_EXTERNAL;
    h->is_connected = 0; /* The directory protocol has consumed its only handle. */
    return (int)(int64_t)status;
#else
    return AVERROR(ENOSYS);
#endif
}

static int vive_file_delete(URLContext *h)
{
    const char *path = h->filename;
    uint64_t status;
#ifdef _WIN32
    const int alternate = AVERROR(EINVAL);
#else
    const int alternate = AVERROR(ENOTDIR);
#endif
    return vive_protocol_file_delete((uintptr_t)path, (const uint8_t *)path, strlen(path), AVERROR(ENOTDIR),
                                     alternate, &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static int vive_file_move(URLContext *src, URLContext *dst)
{
    const char *from = src->filename, *to = dst->filename;
    uint64_t status;
    return vive_protocol_file_move((uintptr_t)from, (const uint8_t *)from, strlen(from), (uintptr_t)to,
                                   (const uint8_t *)to, strlen(to), &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
