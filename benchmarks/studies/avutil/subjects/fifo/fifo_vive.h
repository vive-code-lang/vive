/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_fifo.h>

struct AVFifo {
    uint8_t *data;
    size_t width, capacity, head, tail, grow_limit;
    unsigned flags;
    bool empty;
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
    *f = (AVFifo){ .data = data, .width = width, .capacity = capacity, .grow_limit = limit,
                   .flags = flags, .empty = true };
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
size_t av_fifo_can_read(const AVFifo *f)
{
    if (f->tail <= f->head && !f->empty)
        return f->capacity - f->head + f->tail;
    return f->tail - f->head;
}

size_t av_fifo_can_write(const AVFifo *f) { return f->capacity - av_fifo_can_read(f); }

void av_fifo_reset2(AVFifo *f)
{
    f->head = f->tail = 0;
    f->empty = true;
}

int av_fifo_grow2(AVFifo *f, size_t inc)
{
    uint64_t next, tail;
    uint8_t *data;
    if (!vive_fifo_capacity(f->capacity, inc, SIZE_MAX, &next))
        return AVERROR(EINVAL);
    data = av_realloc_array(f->data, next, f->width);
    if (!data)
        return AVERROR(ENOMEM);
    f->data = data;
    av_assert0(vive_fifo_relocate(data, next * f->width, f->width, f->capacity, next,
                                  f->head, f->tail, f->empty, &tail));
    f->tail = tail;
    f->capacity = next;
    return 0;
}

static int fifo_write_space(AVFifo *f, size_t count)
{
    uint64_t inc;
    if (count <= av_fifo_can_write(f))
        return 0;
    if (!vive_fifo_growth(f->capacity, av_fifo_can_read(f), f->grow_limit, f->flags, count, &inc))
        return AVERROR(ENOSPC);
    return av_fifo_grow2(f, inc);
}

static bool fifo_internal_data(const AVFifo *f, const void *buf, size_t count, size_t skip,
                               int writing, uint64_t *result)
{
    const size_t size = f->capacity * f->width;
    const uintptr_t offset = (uintptr_t)buf - (uintptr_t)f->data;
    return offset < size && vive_fifo_internal_data(f->data, size, f->width, f->capacity,
            f->head, f->tail, av_fifo_can_read(f), skip, count, offset, writing, result);
}

int av_fifo_write(AVFifo *f, const void *buf, size_t count)
{
    uint64_t tail;
    int err = fifo_write_space(f, count);
    if (err < 0)
        return err;
    if (!vive_fifo_write_data(buf, count * f->width, f->data, f->capacity * f->width,
                              f->width, f->capacity, f->tail, av_fifo_can_read(f), count, &tail))
        av_assert0(fifo_internal_data(f, buf, count, 0, 1, &tail));
    f->tail = tail;
    if (count)
        f->empty = false;
    return 0;
}

static bool fifo_peek_data(const AVFifo *f, void *buf, size_t count, size_t offset, uint64_t *end)
{
    size_t used = av_fifo_can_read(f);
    size_t size = count <= used ? count * f->width : 0;
    return vive_fifo_peek_data(f->data, f->capacity * f->width, buf, size,
                               f->width, f->capacity, f->head, used, offset, count, end) ||
           fifo_internal_data(f, buf, count, offset, 0, end);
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
    if (count > f->capacity || f->head >= f->capacity) {
        av_fifo_drain2(f, count);
        return 0;
    }
    if (av_fifo_can_read(f) == count)
        f->empty = true;
    f->head = end;
    return 0;
}

struct FifoCallbackContext {
    AVFifoCB *callback;
    void *opaque;
    const AVFifo *fifo;
};

bool vive_fifo_call(uint64_t context, uint64_t offset, uint64_t offer, uint64_t *done, uint64_t *status,
                    uint64_t *capacity)
{
    const struct FifoCallbackContext *c = (const void *)(uintptr_t)context;
    size_t count = offer;
    *status = (int64_t)c->callback(c->opaque, c->fifo->data + offset, &count);
    *done = count;
    *capacity = c->fifo->capacity;
    return true;
}

static int fifo_callback(const AVFifo *f, AVFifoCB callback, void *opaque, size_t *count,
                         size_t offset, int writing, uint64_t *end)
{
    struct FifoCallbackContext context = { callback, opaque, f };
    uint64_t done, status;
    if (!vive_fifo_callback((uintptr_t)&context, f->width, f->capacity, f->head, f->tail, av_fifo_can_read(f),
                            offset, *count, writing, &done, &status, end)) {
        *count = 0;
        return AVERROR(EINVAL);
    }
    *count = done;
    return (int)status;
}

int av_fifo_write_from_cb(AVFifo *f, AVFifoCB callback, void *opaque, size_t *count)
{
    uint64_t tail;
    int err = fifo_write_space(f, *count);
    if (err < 0)
        return err;
    tail = f->tail;
    err = fifo_callback(f, callback, opaque, count, 0, 1, &tail);
    f->tail = tail;
    if (*count)
        f->empty = false;
    return err;
}

int av_fifo_peek_to_cb(const AVFifo *f, AVFifoCB callback, void *opaque, size_t *count, size_t offset)
{
    uint64_t end;
    return fifo_callback(f, callback, opaque, count, offset, 0, &end);
}

int av_fifo_read_to_cb(AVFifo *f, AVFifoCB callback, void *opaque, size_t *count)
{
    uint64_t end;
    int err = fifo_callback(f, callback, opaque, count, 0, 0, &end);
    av_fifo_drain2(f, *count);
    return err;
}

void av_fifo_drain2(AVFifo *f, size_t count)
{
    uint64_t head;
    size_t used = av_fifo_can_read(f);
    av_assert0(vive_fifo_drain(f->capacity, f->head, used, count, &head));
    if (used == count)
        f->empty = true;
    f->head = head;
}
