/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocols.h>

typedef struct ConcatIO {
    URLContext *h;
    struct concat_data *data;
    const char *source;
    size_t size;
    int flags;
    uint8_t *output;
    char *name;
    URLContext *child;
    AVIOContext *list;
    AVBPrint text;
    unsigned int allocated;
} ConcatIO;

bool ff_vive_concat_error(uint64_t reason, uint64_t *code)
{
    static const int errors[] = { 0, AVERROR(EINVAL), AVERROR(ENOENT), AVERROR(ENOMEM),
                                  AVERROR_INVALIDDATA, AVERROR(ENOSYS), AVERROR(ENAMETOOLONG) };
    *code = errors[reason];
    return true;
}

bool ff_vive_concat_prefix(uint64_t ref)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    av_log(io->h, AV_LOG_ERROR, "URL %s lacks prefix\n", io->source);
    return true;
}

bool ff_vive_concat_list_open(uint64_t ref, uint64_t skip, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffio_open_whitelist(&io->list, io->source + skip, AVIO_FLAG_READ, &h->interrupt_callback,
                                  NULL, h->protocol_whitelist, h->protocol_blacklist);
    return true;
}

bool ff_vive_concat_list_read(uint64_t ref, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    av_bprint_init(&io->text, 0, AV_BPRINT_SIZE_UNLIMITED);
    *status = avio_read_to_bprint(io->list, &io->text, SIZE_MAX);
    return true;
}

bool ff_vive_concat_list_close(uint64_t ref)
{
    avio_closep(&((ConcatIO *)(uintptr_t)ref)->list);
    return true;
}

bool ff_vive_concat_list_parse(uint64_t ref, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    io->source = io->text.str;
    io->size = strlen(io->source);
    return vive_url_concat_entries(ref, (const uint8_t *)io->source, io->size, 0, 1,
                                   SIZE_MAX / sizeof(*io->data->nodes), status);
}

bool ff_vive_concat_list_free(uint64_t ref)
{
    av_bprint_finalize(&((ConcatIO *)(uintptr_t)ref)->text, NULL);
    return true;
}

bool ff_vive_concat_array(uint64_t ref, uint64_t count, uint64_t mode, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    struct concat_nodes *nodes;
    if (mode == 0)
        nodes = av_realloc_array(NULL, count, sizeof(*nodes));
    else if (mode == 1)
        nodes = av_fast_realloc(io->data->nodes, &io->allocated, count * sizeof(*nodes));
    else
        nodes = av_realloc(io->data->nodes, count * sizeof(*nodes));
    if (nodes) io->data->nodes = nodes;
    *status = nodes ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_concat_name(uint64_t ref, uint64_t at, uint64_t length, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    *status = av_reallocp(&io->name, length + 1);
    if (!*status) {
        memcpy(io->name, io->source + at, length);
        io->name[length] = 0;
    }
    return true;
}

bool ff_vive_concat_quoted(uint64_t ref, uint64_t at, uint64_t *status, uint64_t *next)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    size_t room = io->size - at + 1;
    uint64_t length;
    io->name = av_realloc(NULL, room);
    *next = at;
    if (!io->name) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    if (!vive_url_concat_token((const uint8_t *)io->source, io->size, at, (uint8_t *)io->name,
                               room, next, &length)) return false;
    char *small = av_realloc(io->name, length + 1);
    if (small) io->name = small;
    *status = 0;
    return true;
}

bool ff_vive_concat_name_free(uint64_t ref)
{
    av_freep(&((ConcatIO *)(uintptr_t)ref)->name);
    return true;
}

bool ff_vive_concat_open(uint64_t ref, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->child, io->name, io->flags, &h->interrupt_callback,
                                   NULL, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_concat_size(uint64_t ref, uint64_t *size)
{
    *size = ffurl_size(((ConcatIO *)(uintptr_t)ref)->child);
    return true;
}

bool ff_vive_concat_discard(uint64_t ref)
{
    ffurl_closep(&((ConcatIO *)(uintptr_t)ref)->child);
    return true;
}

bool ff_vive_concat_add(uint64_t ref, uint64_t index, uint64_t size)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    io->data->nodes[index] = (struct concat_nodes){ io->child, (int64_t)size };
    io->child = NULL;
    return true;
}

bool ff_vive_concat_close(uint64_t ref, uint64_t index, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    *status = ffurl_closep(&io->data->nodes[index].uc);
    return true;
}

bool ff_vive_concat_free(uint64_t ref)
{
    av_freep(&((ConcatIO *)(uintptr_t)ref)->data->nodes);
    return true;
}

bool ff_vive_concat_publish(uint64_t ref, uint64_t length, uint64_t total)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    io->data->length = length;
    io->data->total_size = total;
    return true;
}

bool ff_vive_concat_node_size(uint64_t ref, uint64_t index, uint64_t *size)
{
    *size = ((ConcatIO *)(uintptr_t)ref)->data->nodes[index].size;
    return true;
}

bool ff_vive_concat_node_read(uint64_t ref, uint64_t index, uint64_t at, uint64_t count, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    *status = ffurl_read(io->data->nodes[index].uc, io->output + at, count);
    return true;
}

bool ff_vive_concat_node_seek(uint64_t ref, uint64_t index, uint64_t offset, uint64_t whence, uint64_t *status)
{
    ConcatIO *io = (ConcatIO *)(uintptr_t)ref;
    *status = ffurl_seek(io->data->nodes[index].uc, (int64_t)offset, whence);
    return true;
}

bool ff_vive_concat_current(uint64_t ref, uint64_t index)
{
    ((ConcatIO *)(uintptr_t)ref)->data->current = index;
    return true;
}

static int concat_open_uri(URLContext *h, const char *uri, int flags, bool listing)
{
    ConcatIO io = { .h = h, .data = h->priv_data, .source = uri, .size = strlen(uri), .flags = flags };
    uint64_t status;
    return vive_url_concat_open((uintptr_t)&io, (const uint8_t *)uri, io.size, listing,
                                SIZE_MAX / sizeof(*io.data->nodes), &status) ? (int)status : AVERROR_BUG;
}
#if CONFIG_CONCAT_PROTOCOL
static int concat_open(URLContext *h, const char *uri, int flags) { return concat_open_uri(h, uri, flags, false); }
#endif
#if CONFIG_CONCATF_PROTOCOL
static int concatf_open(URLContext *h, const char *uri, int flags) { return concat_open_uri(h, uri, flags, true); }
#endif

static int concat_close(URLContext *h)
{
    ConcatIO io = { .h = h, .data = h->priv_data };
    uint64_t status;
    return vive_url_concat_close((uintptr_t)&io, io.data->length, &status) ? (int)status : AVERROR_BUG;
}

static int concat_read(URLContext *h, unsigned char *buf, int size)
{
    ConcatIO io = { .h = h, .data = h->priv_data, .output = buf };
    uint64_t status;
    return vive_url_concat_read((uintptr_t)&io, io.data->length, io.data->current, size,
                                AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}

static int64_t concat_seek(URLContext *h, int64_t pos, int whence)
{
    ConcatIO io = { .h = h, .data = h->priv_data };
    uint64_t status;
    return vive_url_concat_seek((uintptr_t)&io, io.data->length, io.data->current, io.data->total_size,
                                pos, whence, &status) ? (int64_t)status : AVERROR_BUG;
}
