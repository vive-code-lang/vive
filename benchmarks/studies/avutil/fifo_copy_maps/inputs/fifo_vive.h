/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_fifo.h>

struct AVFifo {
    uint8_t *data;
    size_t width, capacity, head, used, grow_limit;
    unsigned flags;
};

AVFifo *av_fifo_alloc2(size_t capacity, size_t width, unsigned flags)
{
    uint64_t limit;
    AVFifo *f;
    uint8_t *data = NULL;
    if (!vive_fifo_init(width, &limit))
        return NULL;
    if (capacity && !(data = av_realloc_array(NULL, capacity, width)))
        return NULL;
    f = av_mallocz(sizeof(*f));
    if (!f) {
        av_free(data);
        return NULL;
    }
    *f = (AVFifo){ .data = data, .width = width, .capacity = capacity, .grow_limit = limit, .flags = flags };
    return f;
}

void av_fifo_freep2(AVFifo **f)
{
    if (*f) {
        av_free((*f)->data);
        av_freep(f);
    }
}

void av_fifo_auto_grow_limit(AVFifo *f, size_t limit) { f->grow_limit = limit; }
size_t av_fifo_elem_size(const AVFifo *f) { return f->width; }
size_t av_fifo_can_read(const AVFifo *f) { return f->used; }
size_t av_fifo_can_write(const AVFifo *f) { return f->capacity - f->used; }
void av_fifo_reset2(AVFifo *f) { f->head = f->used = 0; }

int av_fifo_grow2(AVFifo *f, size_t inc)
{
    uint64_t next, capacity;
    uint8_t *data;
    if (!vive_fifo_capacity(f->capacity, inc, SIZE_MAX, &next))
        return AVERROR(EINVAL);
    data = av_realloc_array(f->data, next, f->width);
    if (!data)
        return AVERROR(ENOMEM);
    f->data = data;
    av_assert0(vive_fifo_relocate(data, next * f->width, f->width, f->capacity, next, f->head, f->used, &capacity));
    f->capacity = capacity;
    return 0;
}

static int fifo_write_space(AVFifo *f, size_t count)
{
    uint64_t inc;
    if (count <= av_fifo_can_write(f))
        return 0;
    if (!vive_fifo_growth(f->capacity, f->used, f->grow_limit, f->flags, count, &inc))
        return AVERROR(ENOSPC);
    return av_fifo_grow2(f, inc);
}

int av_fifo_write(AVFifo *f, const void *buf, size_t count)
{
    uint64_t used;
    int err = fifo_write_space(f, count);
    if (err < 0)
        return err;
    av_assert0(vive_fifo_write_data(buf, count * f->width, f->data, f->capacity * f->width,
                                    f->width, f->capacity, f->head, f->used, count, &used));
    f->used = used;
    return 0;
}

static bool fifo_peek_data(const AVFifo *f, void *buf, size_t count, size_t offset, uint64_t *end)
{
    size_t size = count <= f->used ? count * f->width : 0;
    return vive_fifo_peek_data(f->data, f->capacity * f->width, buf, size,
                               f->width, f->capacity, f->head, f->used, offset, count, end);
}

int av_fifo_peek(const AVFifo *f, void *buf, size_t count, size_t offset)
{
    uint64_t end;
    return fifo_peek_data(f, buf, count, offset, &end) ? 0 : AVERROR(EINVAL);
}

int av_fifo_read(AVFifo *f, void *buf, size_t count)
{
    uint64_t end;
    if (!fifo_peek_data(f, buf, count, 0, &end))
        return AVERROR(EINVAL);
    f->head = end;
    f->used -= count;
    return 0;
}

struct FifoCallbackContext {
    AVFifoCB *callback;
    void *opaque;
    uint8_t *data;
};

bool vive_fifo_call(uint64_t context, uint64_t offset, uint64_t offer, uint64_t *done, uint64_t *status)
{
    const struct FifoCallbackContext *c = (const void *)(uintptr_t)context;
    size_t count = offer;
    *status = (int64_t)c->callback(c->opaque, c->data + offset, &count);
    *done = count;
    return true;
}

static int fifo_callback(const AVFifo *f, AVFifoCB callback, void *opaque, size_t *count,
                         size_t offset, int writing, uint64_t *end)
{
    struct FifoCallbackContext context = { callback, opaque, f->data };
    uint64_t done, status;
    if (!vive_fifo_callback((uintptr_t)&context, f->width, f->capacity, f->head, f->used,
                            offset, *count, writing, &done, &status, end)) {
        *count = 0;
        return AVERROR(EINVAL);
    }
    *count = done;
    return (int)status;
}

int av_fifo_write_from_cb(AVFifo *f, AVFifoCB callback, void *opaque, size_t *count)
{
    uint64_t end;
    int err = fifo_write_space(f, *count);
    if (err < 0)
        return err;
    err = fifo_callback(f, callback, opaque, count, 0, 1, &end);
    f->used += *count;
    return err;
}

int av_fifo_peek_to_cb(const AVFifo *f, AVFifoCB callback, void *opaque, size_t *count, size_t offset)
{
    uint64_t end;
    return fifo_callback(f, callback, opaque, count, offset, 0, &end);
}

int av_fifo_read_to_cb(AVFifo *f, AVFifoCB callback, void *opaque, size_t *count)
{
    uint64_t end = f->head;
    int err = fifo_callback(f, callback, opaque, count, 0, 0, &end);
    f->head = end;
    f->used -= *count;
    return err;
}

void av_fifo_drain2(AVFifo *f, size_t count)
{
    uint64_t head;
    av_assert0(vive_fifo_drain(f->capacity, f->head, f->used, count, &head));
    f->head = head;
    f->used -= count;
}
