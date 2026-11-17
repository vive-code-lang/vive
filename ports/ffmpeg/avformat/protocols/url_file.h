/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocols.h>

typedef struct FileIO {
    URLContext *h;
    const char *name, *destination;
    uint8_t *read_buffer;
    const uint8_t *write_buffer;
} FileIO;

static inline int64_t syscall_result(int64_t ret)
{
    return ret == -1 ? AVERROR(errno) : ret;
}

bool ff_vive_url_file_transfer(uint64_t ref, uint64_t count, uint64_t writing, uint64_t *status)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    FileContext *c = io->h->priv_data;
    *status = syscall_result(writing ? write(c->fd, io->write_buffer, count) : read(c->fd, io->read_buffer, count));
    return true;
}

static int file_transfer(FileIO *io, int size, bool writing)
{
    FileContext *c = io->h->priv_data;
    uint64_t status;
    return vive_url_file_io((uintptr_t)io, size, c->blocksize, writing, c->follow,
                            AVERROR_EOF, AVERROR(EAGAIN), &status) ? (int)status : AVERROR_BUG;
}

static int file_read(URLContext *h, unsigned char *buf, int size)
{
    FileIO io = { .h = h, .read_buffer = buf };
    return file_transfer(&io, size, false);
}

static int file_write(URLContext *h, const unsigned char *buf, int size)
{
    FileIO io = { .h = h, .write_buffer = buf };
    return file_transfer(&io, size, true);
}

bool ff_vive_url_file_stat(uint64_t ref, uint64_t fd, uint64_t *status, uint64_t *kind, uint64_t *size)
{
    struct stat st;
    *status = syscall_result(fstat((int)fd, &st));
    *kind = *size = 0;
    if (!*status) {
        *kind = S_ISFIFO(st.st_mode) ? 1 : (S_ISREG(st.st_mode) || S_ISBLK(st.st_mode)) ? 2 : 0;
        *size = st.st_size;
    }
    return true;
}

bool ff_vive_url_file_descriptor(uint64_t ref, uint64_t fd)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    ((FileContext *)io->h->priv_data)->fd = (int)fd;
    return true;
}

bool ff_vive_url_file_streamed(uint64_t ref, uint64_t mode)
{
    ((FileIO *)(uintptr_t)ref)->h->is_streamed = mode;
    return true;
}

bool ff_vive_url_file_seek(uint64_t ref, uint64_t offset, uint64_t whence, uint64_t *status)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    FileContext *c = io->h->priv_data;
    *status = syscall_result(lseek(c->fd, (int64_t)offset, whence));
    return true;
}

static int64_t file_seek(URLContext *h, int64_t pos, int whence)
{
    FileIO io = { .h = h };
    FileContext *c = h->priv_data;
    uint64_t status;
    return vive_url_file_seek((uintptr_t)&io, c->fd, pos, whence, &status) ? (int64_t)status : AVERROR_BUG;
}

bool ff_vive_url_file_access(uint64_t ref, uint64_t skip, uint64_t mode, uint64_t *status)
{
#if HAVE_ACCESS && defined(R_OK)
    FileIO *io = (FileIO *)(uintptr_t)ref;
    static const int modes[] = { F_OK, R_OK, W_OK };
    *status = syscall_result(access(io->name + skip, modes[mode]));
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_url_file_mode(uint64_t ref, uint64_t skip, uint64_t *status, uint64_t *r, uint64_t *w)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    struct stat st;
    *status = syscall_result(stat(io->name + skip, &st));
    *r = !*status && (st.st_mode & S_IRUSR);
    *w = !*status && (st.st_mode & S_IWUSR);
    return true;
}

static int file_check(URLContext *h, int mask)
{
    FileIO io = { .h = h, .name = h->filename };
    uint64_t status;
#if HAVE_ACCESS && defined(R_OK)
    const bool has_access = true;
#else
    const bool has_access = false;
#endif
    return vive_url_file_check((uintptr_t)&io, (const uint8_t *)io.name, strlen(io.name), mask,
                               has_access, &status) ? (int)status : AVERROR_BUG;
}

#if CONFIG_FILE_PROTOCOL
bool ff_vive_url_file_open(uint64_t ref, uint64_t skip, uint64_t access, uint64_t truncate, uint64_t *fd)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    const int modes[] = { O_RDONLY, O_RDONLY, O_CREAT | O_WRONLY, O_CREAT | O_RDWR };
    int mode = modes[access];
    if ((access & AVIO_FLAG_WRITE) && truncate) mode |= O_TRUNC;
#ifdef O_BINARY
    mode |= O_BINARY;
#endif
    *fd = syscall_result(avpriv_open(io->name + skip, mode, 0666));
    return true;
}

bool ff_vive_url_file_packets(uint64_t ref, uint64_t minimum, uint64_t maximum)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    io->h->min_packet_size = minimum;
    io->h->max_packet_size = maximum;
    return true;
}

static int file_open(URLContext *h, const char *name, int flags)
{
    FileIO io = { .h = h, .name = name };
    FileContext *c = h->priv_data;
    uint64_t status;
    return vive_url_file_open((uintptr_t)&io, (const uint8_t *)name, strlen(name),
                              flags & AVIO_FLAG_READ_WRITE, c->trunc, c->pkt_size, c->seekable,
                              h->min_packet_size, h->max_packet_size, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_url_file_rmdir(uint64_t ref, uint64_t skip, uint64_t *status)
{
#if HAVE_UNISTD_H
    *status = syscall_result(rmdir(((FileIO *)(uintptr_t)ref)->name + skip));
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_url_file_unlink(uint64_t ref, uint64_t skip, uint64_t *status)
{
#if HAVE_UNISTD_H
    *status = syscall_result(unlink(((FileIO *)(uintptr_t)ref)->name + skip));
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

static int file_delete(URLContext *h)
{
    FileIO io = { .h = h, .name = h->filename };
    uint64_t status;
#ifdef _WIN32
    const int also_not_dir = AVERROR(EINVAL);
#else
    const int also_not_dir = AVERROR(ENOTDIR);
#endif
    return vive_url_file_delete((uintptr_t)&io, (const uint8_t *)io.name, strlen(io.name),
                                AVERROR(ENOTDIR), also_not_dir, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_url_file_rename(uint64_t ref, uint64_t src, uint64_t dst, uint64_t *status)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    *status = syscall_result(rename(io->name + src, io->destination + dst));
    return true;
}

static int file_move(URLContext *from, URLContext *to)
{
    FileIO io = { .h = from, .name = from->filename, .destination = to->filename };
    uint64_t status;
    return vive_url_file_move((uintptr_t)&io, (const uint8_t *)io.name, strlen(io.name),
                              (const uint8_t *)io.destination, strlen(io.destination), &status)
           ? (int)status : AVERROR_BUG;
}

#if HAVE_LSTAT
typedef struct FileDirectory {
    URLContext *h;
    AVIODirEntry **out;
    struct dirent *entry;
} FileDirectory;

bool ff_vive_url_dir_allocate(uint64_t ref)
{
    FileDirectory *dir = (FileDirectory *)(uintptr_t)ref;
    *dir->out = ff_alloc_dir_entry();
    return *dir->out != NULL;
}

bool ff_vive_url_dir_next(uint64_t ref, uint64_t *found, uint64_t *error, uint64_t *length, uint64_t *head)
{
    FileDirectory *dir = (FileDirectory *)(uintptr_t)ref;
    FileContext *c = dir->h->priv_data;
    errno = 0;
    dir->entry = readdir(c->dir);
    *error = AVERROR(errno);
    *found = dir->entry != NULL;
    *length = *head = 0;
    if (dir->entry) {
        const unsigned char *s = (const unsigned char *)dir->entry->d_name;
        *length = strlen((const char *)s);
        *head = s[0] | ((uint64_t)(s[0] ? s[1] : 0) << 8);
    }
    return true;
}

bool ff_vive_url_dir_release(uint64_t ref)
{
    av_freep(((FileDirectory *)(uintptr_t)ref)->out);
    return true;
}

bool ff_vive_url_dir_stat(uint64_t ref, uint64_t *mode, uint64_t *mtime, uint64_t *atime, uint64_t *ctime)
{
    FileDirectory *dir = (FileDirectory *)(uintptr_t)ref;
    AVIODirEntry *out = *dir->out;
    struct stat st;
    char *path = av_append_path_component(dir->h->filename, dir->entry->d_name);
    if (!path) return false;
    int status = lstat(path, &st);
    av_free(path);
    if (status) return false;
    out->type = S_ISDIR(st.st_mode) ? AVIO_ENTRY_DIRECTORY : S_ISFIFO(st.st_mode) ? AVIO_ENTRY_NAMED_PIPE :
                S_ISCHR(st.st_mode) ? AVIO_ENTRY_CHARACTER_DEVICE : S_ISBLK(st.st_mode) ? AVIO_ENTRY_BLOCK_DEVICE :
                S_ISLNK(st.st_mode) ? AVIO_ENTRY_SYMBOLIC_LINK : S_ISSOCK(st.st_mode) ? AVIO_ENTRY_SOCKET :
                S_ISREG(st.st_mode) ? AVIO_ENTRY_FILE : AVIO_ENTRY_UNKNOWN;
    out->group_id = st.st_gid;
    out->user_id = st.st_uid;
    out->size = st.st_size;
    *mode = st.st_mode;
    *mtime = st.st_mtime;
    *atime = st.st_atime;
    *ctime = st.st_ctime;
    return true;
}

bool ff_vive_url_dir_times(uint64_t ref, uint64_t mode, uint64_t mtime, uint64_t atime, uint64_t ctime)
{
    AVIODirEntry *out = *(((FileDirectory *)(uintptr_t)ref)->out);
    out->filemode = mode;
    out->modification_timestamp = mtime;
    out->access_timestamp = atime;
    out->status_change_timestamp = ctime;
    return true;
}

bool ff_vive_url_dir_name(uint64_t ref)
{
    FileDirectory *dir = (FileDirectory *)(uintptr_t)ref;
    (*dir->out)->name = av_strdup(dir->entry->d_name);
    return true;
}
#endif

static int file_read_dir(URLContext *h, AVIODirEntry **out)
{
#if HAVE_LSTAT
    FileDirectory dir = { h, out };
    uint64_t status;
    return vive_url_file_directory((uintptr_t)&dir, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}
#endif

#if CONFIG_FD_PROTOCOL || CONFIG_PIPE_PROTOCOL
static int fd_dup(URLContext *h, int oldfd);

bool ff_vive_url_file_dup(uint64_t ref, uint64_t fd, uint64_t *status)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    *status = syscall_result(fd_dup(io->h, (int)fd));
    return true;
}

bool ff_vive_url_file_bad_fd(uint64_t ref)
{
    FileIO *io = (FileIO *)(uintptr_t)ref;
    av_log(io->h, AV_LOG_ERROR, "Doesn't support pass file descriptor via URL, please set it via -fd {num}\n");
    return true;
}

static int file_open_descriptor(URLContext *h, const char *name, int flags, bool pipe)
{
    FileIO io = { .h = h, .name = name };
    FileContext *c = h->priv_data;
    uint64_t status;
    return vive_url_fd_open((uintptr_t)&io, (const uint8_t *)name, strlen(name), c->fd,
                            flags & AVIO_FLAG_WRITE, pipe, sizeof(long) * CHAR_BIT, AVERROR(EINVAL), &status)
           ? (int)status : AVERROR_BUG;
}
#if CONFIG_PIPE_PROTOCOL
static int pipe_open(URLContext *h, const char *name, int flags) { return file_open_descriptor(h, name, flags, true); }
#endif
#if CONFIG_FD_PROTOCOL
static int fd_open(URLContext *h, const char *name, int flags) { return file_open_descriptor(h, name, flags, false); }
#endif
#endif
