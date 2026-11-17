/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FTPSession {
    FTPContext *s;
    URLContext *h;
    char *reply;
    const char *url;
    char *path;
    const char *destination;
    uint8_t *dst;
    const uint8_t *src;
    int size;
} FTPSession;

bool ff_vive_ftp_error(uint64_t ref, uint64_t kind, uint64_t *status)
{
    static const int errors[] = { AVERROR(EIO), AVERROR(ENOSYS), AVERROR(EACCES), AVERROR(ENOMEM) };
    *status = errors[kind];
    return true;
}

bool ff_vive_ftp_await(uint64_t ref, const uint8_t *codes, size_t size,
                       uint64_t capture, uint64_t *status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    av_freep(&op->reply);
    *status = ftp_status_text(op->s, capture ? &op->reply : NULL, codes, size);
    return true;
}

bool ff_vive_ftp_issue(uint64_t ref, const uint8_t *verb, size_t nverb, uint64_t operand,
                       uint64_t number, const uint8_t *codes, size_t ncodes, uint64_t capture,
                       uint64_t wide, uint64_t *formatted, uint64_t *status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    FTPContext *s = op->s;
    char decimal[32];
    uint8_t command[MAX_URL_SIZE];
    const char *arg = "";
    uint64_t length;
    switch (operand) {
    case 1: arg = s->user; break;
    case 2: arg = s->password; break;
    case 3: arg = s->path; break;
    case 4: snprintf(decimal, sizeof(decimal), "%"PRId64, (int64_t)number); arg = decimal; break;
    case 5: arg = op->destination; break;
    }
    if (!vive_url_ftp_command(verb, nverb, (const uint8_t *)arg, strlen(arg), command,
                              wide ? sizeof(command) : CONTROL_BUFFER_SIZE, operand != 0,
                              operand == 1 || operand == 2, AVERROR(ENOSYS), AVERROR(EINVAL), formatted, &length))
        return false;
    av_freep(&op->reply);
    if ((int)*formatted < 0) {
        *status = *formatted;
        return true;
    }
    if (!s->conn_control) {
        *status = AVERROR(EIO);
        return true;
    }
    int written = ffurl_write(s->conn_control, command, (int)length);
    if (written <= 0) {
        *status = written ? written : -1;
        return true;
    }
    if (ncodes)
        return ff_vive_ftp_await(ref, codes, ncodes, capture, status);
    *status = 0;
    return true;
}

bool ff_vive_ftp_has_password(uint64_t ref, uint64_t *present)
{
    *present = ((FTPSession *)(uintptr_t)ref)->s->password != NULL;
    return true;
}

static bool ftp_reply_contains(const char *source, const uint8_t *needle, size_t size, uint64_t *found)
{
    if (!source) { *found = 0; return true; }
    return vive_url_ftp_contains((const uint8_t *)source, strlen(source), needle, size, found);
}

bool ff_vive_ftp_response_has(uint64_t ref, const uint8_t *needle, size_t size, uint64_t *found)
{
    return ftp_reply_contains(((FTPSession *)(uintptr_t)ref)->reply, needle, size, found);
}

bool ff_vive_ftp_features_clear(uint64_t ref)
{
    av_freep(&((FTPSession *)(uintptr_t)ref)->s->features);
    return true;
}

bool ff_vive_ftp_features_save(uint64_t ref)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    op->s->features = op->reply;
    op->reply = NULL;
    return true;
}

bool ff_vive_ftp_utf8(uint64_t ref)
{
    ((FTPSession *)(uintptr_t)ref)->s->utf8 = 1;
    return true;
}

bool ff_vive_ftp_feature(uint64_t ref, const uint8_t *needle, size_t size, uint64_t *found)
{
    return ftp_reply_contains(((FTPSession *)(uintptr_t)ref)->s->features, needle, size, found);
}

bool ff_vive_ftp_session_state(uint64_t ref, uint64_t state)
{
    ((FTPSession *)(uintptr_t)ref)->s->state = (FTPState)state;
    return true;
}

bool ff_vive_ftp_listing_method(uint64_t ref, uint64_t method)
{
    ((FTPSession *)(uintptr_t)ref)->s->listing_method = (FTPListingMethod)method;
    return true;
}

bool ff_vive_ftp_set_size(uint64_t ref, uint64_t accepted, uint64_t *valid)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    uint64_t size = -1;
    *valid = 0;
    if (accepted && op->reply &&
        !vive_url_ftp_size((uint8_t *)op->reply, strlen(op->reply), valid, &size))
        return false;
    op->s->filesize = (int64_t)size;
    return true;
}

bool ff_vive_ftp_save_pwd(uint64_t ref, uint64_t *status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    uint64_t found = 0, at = 0, size = 0;
    if (op->reply &&
        !vive_url_ftp_directory_name((uint8_t *)op->reply, strlen(op->reply), &found, &at, &size))
        return false;
    if (found) {
        op->s->path = av_strndup(op->reply + at, size);
        *status = op->s->path ? 0 : AVERROR(ENOMEM);
    } else {
        *status = AVERROR(EIO);
    }
    return true;
}

bool ff_vive_ftp_passive_port(uint64_t ref, uint64_t extended, uint64_t accepted, uint64_t *valid)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    uint64_t port = -1;
    *valid = 0;
    if (accepted && op->reply &&
        !vive_url_ftp_passive((uint8_t *)op->reply, strlen(op->reply), extended, valid, &port))
        return false;
    op->s->server_data_port = *valid ? (int)port : -1;
    return true;
}
