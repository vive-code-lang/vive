/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocol_outputs.h>

typedef struct TeeIO {
    URLContext *h;
    TeeContext *c;
    const char *source;
    size_t length;
    char *token, *name;
    AVDictionary *options;
    int flags;
    const uint8_t *buffer;
    int size;
} TeeIO;

bool ff_vive_tee_token(uint64_t ref, uint64_t at, uint64_t *status, uint64_t *next)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    size_t room = io->length - at + 1;
    uint64_t used;
    io->token = av_realloc(NULL, room);
    *next = at;
    if (!io->token) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    if (!vive_url_tee_token((const uint8_t *)io->source, io->length, at, (uint8_t *)io->token, room,
                            next, &used)) return false;
    char *small = av_realloc(io->token, used + 1);
    if (small) io->token = small;
    *status = 0;
    return true;
}

bool ff_vive_tee_reserve(uint64_t ref, uint64_t count, uint64_t *status)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    ChildContext *children = av_realloc_array(io->c->child, count, sizeof(*children));
    if (children) {
        io->c->child = children;
        children[count - 1] = (ChildContext){ 0 };
    }
    *status = children ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_tee_parse(uint64_t ref, uint64_t *status)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    *status = ff_tee_parse_slave_options(io->h, io->token, &io->options, &io->name);
    return true;
}

bool ff_vive_tee_open_child(uint64_t ref, uint64_t index, uint64_t *status)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->c->child[index].url_context, io->name, io->flags,
                                   &h->interrupt_callback, &io->options, h->protocol_whitelist,
                                   h->protocol_blacklist, h);
    return true;
}

bool ff_vive_tee_release_name(uint64_t ref)
{
    av_freep(&((TeeIO *)(uintptr_t)ref)->token);
    return true;
}

bool ff_vive_tee_release_options(uint64_t ref)
{
    av_dict_free(&((TeeIO *)(uintptr_t)ref)->options);
    return true;
}

bool ff_vive_tee_write_child(uint64_t ref, uint64_t index, uint64_t *status)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    *status = ffurl_write(io->c->child[index].url_context, io->buffer, io->size);
    return true;
}

bool ff_vive_tee_close_child(uint64_t ref, uint64_t index, uint64_t *status)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    *status = ffurl_closep(&io->c->child[index].url_context);
    return true;
}

bool ff_vive_tee_free_children(uint64_t ref)
{
    TeeContext *c = ((TeeIO *)(uintptr_t)ref)->c;
    av_freep(&c->child);
    c->child_count = 0;
    return true;
}

bool ff_vive_tee_child_info(uint64_t ref, uint64_t index, uint64_t *streamed, uint64_t *packet)
{
    URLContext *child = ((TeeIO *)(uintptr_t)ref)->c->child[index].url_context;
    *streamed = child->is_streamed;
    *packet = child->max_packet_size;
    return true;
}

bool ff_vive_tee_finish_open(uint64_t ref, uint64_t count, uint64_t streamed, uint64_t packet)
{
    TeeIO *io = (TeeIO *)(uintptr_t)ref;
    io->c->child_count = count;
    io->h->is_streamed = streamed;
    io->h->max_packet_size = packet;
    return true;
}

static int tee_open(URLContext *h, const char *filename, int flags)
{
    TeeIO io = { .h = h, .c = h->priv_data, .source = filename, .length = strlen(filename), .flags = flags };
    uint64_t status;
    return vive_url_tee_open((uintptr_t)&io, (const uint8_t *)filename, io.length, &status)
           ? (int)status : AVERROR_BUG;
}

static int tee_write(URLContext *h, const unsigned char *buf, int size)
{
    TeeIO io = { .h = h, .c = h->priv_data, .buffer = buf, .size = size };
    uint64_t status;
    return vive_url_tee_process((uintptr_t)&io, io.c->child_count, 1, size, &status) ? (int)status : AVERROR_BUG;
}

static int tee_close(URLContext *h)
{
    TeeIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_tee_process((uintptr_t)&io, io.c->child_count, 0, 0, &status) ? (int)status : AVERROR_BUG;
}
