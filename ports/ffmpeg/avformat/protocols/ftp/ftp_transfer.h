/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ftp_set_streamed(uint64_t ref, uint64_t value)
{
    ((FTPSession *)(uintptr_t)ref)->h->is_streamed = (int)value;
    return true;
}

bool ff_vive_ftp_state(uint64_t ref, uint64_t *state, uint64_t *connected)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    *state = s->state;
    *connected = s->conn_data != NULL;
    return true;
}

bool ff_vive_ftp_position(uint64_t ref, uint64_t pos)
{
    ((FTPSession *)(uintptr_t)ref)->s->position = (int64_t)pos;
    return true;
}

bool ff_vive_ftp_progress(uint64_t ref, uint64_t pos, uint64_t size)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    s->position = (int64_t)pos;
    s->filesize = (int64_t)size;
    return true;
}

bool ff_vive_ftp_transfer(uint64_t ref, uint64_t write, uint64_t *status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    *status = write ? ffurl_write(op->s->conn_data, op->src, op->size)
                    : ffurl_read(op->s->conn_data, op->dst, op->size);
    return true;
}

bool ff_vive_ftp_end_error(uint64_t ref, uint64_t status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    int code = (int)status;
    av_log(op->h, AV_LOG_ERROR, "FTP transfer failed: %s\n",
           op->reply ? op->reply : code < 0 ? av_err2str(code) : "?");
    return true;
}

bool ff_vive_ftp_message(uint64_t ref, uint64_t kind)
{
    static const char *const message[] = { "FTP open failed\n", "Seeking to negative position.\n", "FTP read failed\n",
                                           "FTP write failed\n", "Reconnect to FTP server.\n" };
    static const int levels[] = { AV_LOG_ERROR, AV_LOG_ERROR, AV_LOG_DEBUG, AV_LOG_ERROR, AV_LOG_INFO };
    av_log(((FTPSession *)(uintptr_t)ref)->h, levels[kind], "%s", message[kind]);
    return true;
}

bool ff_vive_ftp_free_fields(uint64_t ref)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    av_freep(&s->user);
    av_freep(&s->password);
    av_freep(&s->hostname);
    av_freep(&s->path);
    av_freep(&s->features);
    av_freep(&s->dir_buffer);
    return true;
}

bool ff_vive_ftp_alloc_dir(uint64_t ref)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    s->dir_buffer = av_malloc(DIR_BUFFER_SIZE);
    if (!s->dir_buffer) return false;
    s->dir_buffer[0] = 0;
    return true;
}

bool ff_vive_ftp_forward(uint64_t ref, uint64_t shutdown, uint64_t flags, uint64_t *status)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    *status = shutdown ? ffurl_shutdown(s->conn_data, (int)flags) : ffurl_get_file_handle(s->conn_data);
    return true;
}

static int64_t ftp_result(FTPSession *op, bool ok, const uint64_t *status)
{
    av_freep(&op->reply);
    return ok ? (int64_t)*status : AVERROR_BUG;
}

static int ftp_open(URLContext *h, const char *url, int flags)
{
    char path[MAX_URL_SIZE];
    FTPSession op = { .s = h->priv_data, .h = h, .url = url, .path = path };
    uint64_t status;
    bool ok = vive_url_ftp_open((uintptr_t)&op, flags & AVIO_FLAG_WRITE, op.s->write_seekable, &status);
    return (int)ftp_result(&op, ok, &status);
}

static int64_t ftp_seek(URLContext *h, int64_t pos, int whence)
{
    FTPSession op = { .s = h->priv_data, .h = h };
    uint64_t status;
    bool ok = vive_url_ftp_seek((uintptr_t)&op, pos, whence, op.s->position, op.s->filesize, h->is_streamed,
                                AVERROR(EIO), AVERROR(EINVAL), &status);
    return ftp_result(&op, ok, &status);
}

static int ftp_transfer(FTPSession *op, int write)
{
    uint64_t status;
    bool ok = vive_url_ftp_transfer((uintptr_t)op, write, op->h->is_streamed, op->s->position, op->s->filesize,
                                    AVERROR_EOF, AVERROR(EIO), &status);
    return (int)ftp_result(op, ok, &status);
}

static int ftp_read(URLContext *h, uint8_t *dst, int size)
{
    FTPSession op = { .s = h->priv_data, .h = h, .dst = dst, .size = size };
    return ftp_transfer(&op, 0);
}

static int ftp_write(URLContext *h, const uint8_t *src, int size)
{
    FTPSession op = { .s = h->priv_data, .h = h, .src = src, .size = size };
    return ftp_transfer(&op, 1);
}

static int ftp_close(URLContext *h)
{
    FTPSession op = { .s = h->priv_data, .h = h };
    return vive_url_ftp_close((uintptr_t)&op) ? 0 : AVERROR_BUG;
}

static int ftp_open_dir(URLContext *h)
{
    char path[MAX_URL_SIZE];
    FTPSession op = { .s = h->priv_data, .h = h, .url = h->filename, .path = path };
    uint64_t status;
    bool ok = vive_url_ftp_open_directory((uintptr_t)&op, &status);
    return (int)ftp_result(&op, ok, &status);
}

static int ftp_close_dir(URLContext *h) { return ftp_close(h); }

static int ftp_change_path(URLContext *h, URLContext *other)
{
    char path[MAX_URL_SIZE], dest[MAX_URL_SIZE];
    FTPSession op = { .s = h->priv_data, .h = h, .url = h->filename, .path = path, .destination = dest };
    uint64_t status;
    if (other) av_url_split(NULL, 0, NULL, 0, NULL, 0, NULL, dest, sizeof(dest), other->filename);
    bool ok = vive_url_ftp_change_path((uintptr_t)&op, other != NULL, &status);
    return (int)ftp_result(&op, ok, &status);
}

static int ftp_move(URLContext *src, URLContext *dst) { return ftp_change_path(src, dst); }
static int ftp_delete(URLContext *h) { return ftp_change_path(h, NULL); }

static int ftp_socket(URLContext *h, bool shutdown, int flags)
{
    FTPSession op = { .s = h->priv_data, .h = h };
    uint64_t status;
    return vive_url_ftp_socket((uintptr_t)&op, shutdown, flags, &status) ? (int)status : AVERROR_BUG;
}

static int ftp_shutdown(URLContext *h, int flags) { return ftp_socket(h, true, flags); }
static int ftp_get_file_handle(URLContext *h) { return ftp_socket(h, false, 0); }
