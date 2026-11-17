/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FTPDirectory {
    FTPContext *s;
    AVIODirEntry **entry;
} FTPDirectory;

bool ff_vive_ftp_entry_name(uint64_t ref, const uint8_t *text, size_t size)
{
    AVIODirEntry *entry = *(((FTPDirectory *)(uintptr_t)ref)->entry);
    av_free(entry->name);
    entry->name = av_strndup((const char *)text, size);
    return true;
}

bool ff_vive_ftp_entry_date(uint64_t ref, const uint8_t *text, size_t size)
{
    AVIODirEntry *entry = *(((FTPDirectory *)(uintptr_t)ref)->entry);
    char value[DIR_BUFFER_SIZE];
    struct tm tv = {0};
    memcpy(value, text, size);
    value[size] = 0;
    av_small_strptime(value, "%Y%m%d%H%M%S", &tv);
    entry->modification_timestamp = INT64_C(1000000) * av_timegm(&tv);
    return true;
}

bool ff_vive_ftp_entry_field(uint64_t ref, uint64_t field, uint64_t value)
{
    AVIODirEntry *entry = *(((FTPDirectory *)(uintptr_t)ref)->entry);
    switch (field) {
    case 0: entry->type = (int)value; break;
    case 1: entry->filemode = (int64_t)value; break;
    case 2: entry->user_id = (int64_t)value; break;
    case 3: entry->group_id = (int64_t)value; break;
    case 4: entry->size = (int64_t)value; break;
    }
    return true;
}

bool ff_vive_ftp_entry_new(uint64_t ref, uint64_t utf8)
{
    FTPDirectory *dir = (FTPDirectory *)(uintptr_t)ref;
    *dir->entry = ff_alloc_dir_entry();
    if (!*dir->entry) return false;
    (*dir->entry)->utf8 = (int)utf8;
    return true;
}

bool ff_vive_ftp_entry_drop(uint64_t ref)
{
    avio_free_directory_entry(((FTPDirectory *)(uintptr_t)ref)->entry);
    return true;
}

bool ff_vive_ftp_entry_end(uint64_t ref)
{
    *(((FTPDirectory *)(uintptr_t)ref)->entry) = NULL;
    return true;
}

bool ff_vive_ftp_dir_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *status)
{
    *status = ffurl_read(((FTPDirectory *)(uintptr_t)ref)->s->conn_data, data, (int)size);
    return true;
}

static int ftp_read_dir(URLContext *h, AVIODirEntry **next)
{
    FTPContext *s = h->priv_data;
    FTPDirectory dir = { s, next };
    uint64_t status, start, used;
    *next = NULL;
    if (!vive_url_ftp_read_directory((uintptr_t)&dir, (uint8_t *)s->dir_buffer, DIR_BUFFER_SIZE,
                                     s->dir_buffer_offset, s->dir_buffer_size, s->listing_method, s->utf8,
                                     AVERROR(EIO), AVERROR(ENOMEM), &status, &start, &used))
        return AVERROR_BUG;
    s->dir_buffer_offset = start;
    s->dir_buffer_size = used;
    return (int)status;
}
