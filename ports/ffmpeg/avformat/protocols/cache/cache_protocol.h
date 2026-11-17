/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_cache.h>

typedef struct CacheIO {
    URLContext *h;
    CacheContext *c;
    const char *uri;
    int flags;
    AVDictionary **options;
    CacheEntry *predecessor, *pending;
    struct AVTreeNode *node;
} CacheIO;

static int cache_compare(const void *key, const void *element)
{
    uint64_t order;
    av_assert0(vive_url_cache_compare(*(const int64_t *)key, ((const CacheEntry *)element)->logical_pos, &order));
    return (int)order;
}

bool ff_vive_cache_state(uint64_t ref, uint64_t *logical, uint64_t *disk, uint64_t *inner,
                         uint64_t *end, uint64_t *eof, uint64_t *limit)
{
    CacheContext *c = ((CacheIO *)(uintptr_t)ref)->c;
    *logical = c->logical_pos;
    *disk = c->cache_pos;
    *inner = c->inner_pos;
    *end = c->end;
    *eof = c->is_true_eof;
    *limit = c->read_ahead_limit;
    return true;
}

bool ff_vive_cache_store(uint64_t ref, uint64_t logical, uint64_t disk, uint64_t inner, uint64_t end, uint64_t eof)
{
    CacheContext *c = ((CacheIO *)(uintptr_t)ref)->c;
    c->logical_pos = (int64_t)logical;
    c->cache_pos = (int64_t)disk;
    c->inner_pos = (int64_t)inner;
    c->end = (int64_t)end;
    c->is_true_eof = eof;
    return true;
}

bool ff_vive_cache_statistic(uint64_t ref, uint64_t cached)
{
    CacheContext *c = ((CacheIO *)(uintptr_t)ref)->c;
    if (cached) ++c->cache_hit;
    else ++c->cache_miss;
    return true;
}

bool ff_vive_cache_file_seek(uint64_t ref, uint64_t pos, uint64_t whence, uint64_t *result)
{
    *result = lseek(((CacheIO *)(uintptr_t)ref)->c->fd, (int64_t)pos, whence);
    return true;
}

bool ff_vive_cache_file_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *result)
{
    *result = read(((CacheIO *)(uintptr_t)ref)->c->fd, data, size);
    return true;
}

bool ff_vive_cache_file_write(uint64_t ref, const uint8_t *data, size_t size, uint64_t *result)
{
    *result = write(((CacheIO *)(uintptr_t)ref)->c->fd, data, size);
    return true;
}

bool ff_vive_cache_child_seek(uint64_t ref, uint64_t pos, uint64_t whence, uint64_t *result)
{
    *result = ffurl_seek(((CacheIO *)(uintptr_t)ref)->c->inner, (int64_t)pos, whence);
    return true;
}

bool ff_vive_cache_child_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *result)
{
    *result = ffurl_read(((CacheIO *)(uintptr_t)ref)->c->inner, data, size);
    return true;
}

bool ff_vive_cache_predecessor(uint64_t ref, uint64_t logical, uint64_t *found, uint64_t *start,
                               uint64_t *physical, uint64_t *width)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    int64_t key = logical;
    void *neighbors[2] = { NULL, NULL };
    CacheEntry *exact = av_tree_find(io->c->root, &key, cache_compare, neighbors);
    CacheEntry *e = io->predecessor = exact ? exact : neighbors[0];
    *found = e != NULL;
    *start = e ? e->logical_pos : 0;
    *physical = e ? e->physical_pos : 0;
    *width = e ? e->size : 0;
    return true;
}

bool ff_vive_cache_extend(uint64_t ref, uint64_t width)
{
    ((CacheIO *)(uintptr_t)ref)->predecessor->size += width;
    return true;
}

bool ff_vive_cache_entry_alloc(uint64_t ref)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    io->pending = av_malloc(sizeof(*io->pending));
    io->node = av_tree_node_alloc();
    return io->pending && io->node;
}

bool ff_vive_cache_entry_insert(uint64_t ref, uint64_t logical, uint64_t physical, uint64_t width)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    CacheEntry *other;
    *io->pending = (CacheEntry){ logical, physical, width };
    other = av_tree_insert(&io->c->root, io->pending, cache_compare, &io->node);
    return !other || other == io->pending;
}

bool ff_vive_cache_entry_drop(uint64_t ref)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    av_free(io->pending);
    av_free(io->node);
    return true;
}

bool ff_vive_cache_temp(uint64_t ref, uint64_t *fd)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    *fd = io->c->fd = avpriv_tempfile("ffcache", &io->c->filename, 0, io->h);
    return true;
}

bool ff_vive_cache_unlink(uint64_t ref, uint64_t *result)
{
    *result = unlink(((CacheIO *)(uintptr_t)ref)->c->filename);
    return true;
}

bool ff_vive_cache_name_free(uint64_t ref)
{
    av_freep(&((CacheIO *)(uintptr_t)ref)->c->filename);
    return true;
}

bool ff_vive_cache_open(uint64_t ref, uint64_t skip, uint64_t *status)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->c->inner, io->uri + skip, io->flags, &h->interrupt_callback,
                                   io->options, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_cache_temp_close(uint64_t ref)
{
    close(((CacheIO *)(uintptr_t)ref)->c->fd);
    return true;
}

bool ff_vive_cache_inner_close(uint64_t ref)
{
    ffurl_closep(&((CacheIO *)(uintptr_t)ref)->c->inner);
    return true;
}

static int cache_free_entry(void *unused, void *entry)
{
    av_free(entry);
    return 0;
}

bool ff_vive_cache_tree_free(uint64_t ref)
{
    CacheContext *c = ((CacheIO *)(uintptr_t)ref)->c;
    av_tree_enumerate(c->root, NULL, NULL, cache_free_entry);
    av_tree_destroy(c->root);
    return true;
}

bool ff_vive_cache_log(uint64_t ref, uint64_t kind, uint64_t pos)
{
    CacheIO *io = (CacheIO *)(uintptr_t)ref;
    static const char *const errors[] = { "seek in cache failed\n", "write in cache failed\n",
        "av_tree_insert failed\n", "Failed to perform internal seek\n" };
    if (kind < 4) av_log(io->h, AV_LOG_ERROR, "%s", errors[kind]);
    else if (kind == 4) av_log(io->h, AV_LOG_ERROR, "Inner protocol failed to seekback end : %"PRId64"\n", (int64_t)pos);
    else if (kind == 5) av_log(io->h, AV_LOG_ERROR, "Failed to create tempfile\n");
    else if (kind == 6) av_log(io->h, AV_LOG_INFO, "Statistics, cache hits:%"PRId64" cache misses:%"PRId64"\n",
                               io->c->cache_hit, io->c->cache_miss);
    else av_log(io->h, AV_LOG_ERROR, "Could not delete %s.\n", io->c->filename);
    return true;
}

static int cache_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    CacheIO io = { .h = h, .c = h->priv_data, .uri = uri, .flags = flags, .options = options };
    uint64_t status;
    return vive_url_cache_open((uintptr_t)&io, (const uint8_t *)uri, strlen(uri), &status) ? (int)status : AVERROR_BUG;
}

static int cache_read(URLContext *h, unsigned char *buffer, int size)
{
    CacheIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_cache_read((uintptr_t)&io, buffer, size, AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_cache_discard(uint64_t ref, uint64_t count, uint64_t *status)
{
    uint8_t buffer[32768];
    *status = cache_read(((CacheIO *)(uintptr_t)ref)->h, buffer, count);
    return true;
}

static int64_t cache_seek(URLContext *h, int64_t pos, int whence)
{
    CacheIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_cache_seek((uintptr_t)&io, pos, whence, AVERROR_EOF, &status) ? (int64_t)status : AVERROR_BUG;
}

static int cache_close(URLContext *h)
{
    CacheIO io = { .h = h, .c = h->priv_data };
    return vive_url_cache_close((uintptr_t)&io, io.c->filename != NULL) ? 0 : AVERROR_BUG;
}
