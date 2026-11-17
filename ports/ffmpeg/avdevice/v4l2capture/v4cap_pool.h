/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_v4cap.h>
#include "libavutil/thread.h"

typedef struct {
    struct video_data *device;
    AVMutex lock;
    void **data;
    unsigned *length;
    int count, mapped;
    int (*unmap)(void *, size_t);
} V4CapturePool;

typedef struct {
    AVBufferRef *pool_ref;
    unsigned index;
} V4PacketLease;

typedef struct {
    struct v4l2_buffer value;
    struct v4l2_plane planes[VIDEO_MAX_PLANES];
} V4CaptureBuffer;

static V4CaptureBuffer *capture_buffer(V4CaptureBuffer *buf, struct video_data *s, unsigned index)
{
    buf->value.type = s->buf_type;
    buf->value.index = index;
    buf->value.memory = V4L2_MEMORY_MMAP;
    if (s->multiplanar) {
        buf->value.m.planes = buf->planes;
        buf->value.length = VIDEO_MAX_PLANES;
    }
    return buf;
}

static struct video_data *capture_state(uint64_t h) { return ((AVFormatContext *)(uintptr_t)h)->priv_data; }
static V4CapturePool *capture_pool(const struct video_data *s) { return (void *)s->pool_ref->data; }

static void free_capture_pool(void *unused, uint8_t *data)
{
    V4CapturePool *p = (void *)data;
    for (int i = 0; i < p->mapped; i++)
        p->unmap(p->data[i], p->length[i]);
    av_free(p->data);
    av_free(p->length);
    ff_mutex_destroy(&p->lock);
    av_free(p);
}

/* A queued AVPacket keeps its mapping alive even after avformat_close_input.
 * Device close detaches the ioctl endpoint under this pool's lock. */
static int capture_enqueue(struct video_data *s, unsigned index)
{
    V4CaptureBuffer local = {0};
    struct v4l2_buffer *buf = &capture_buffer(&local,s,index)->value;
    int ret = s->ioctl_f(s->fd, VIDIOC_QBUF, buf);
    if (ret < 0) return AVERROR(errno);
    atomic_fetch_add(&s->buffers_queued, 1);
    return 0;
}

static void release_capture_packet(void *opaque, uint8_t *unused)
{
    V4PacketLease *lease = opaque;
    V4CapturePool *p = (void *)lease->pool_ref->data;
    ff_mutex_lock(&p->lock);
    if (p->device)
        capture_enqueue(p->device, lease->index);
    ff_mutex_unlock(&p->lock);
    av_buffer_unref(&lease->pool_ref);
    av_free(lease);
}

bool ff_vc_request(uint64_t h, uint64_t *code, uint64_t *count)
{
    struct video_data *s = capture_state(h);
    struct v4l2_requestbuffers req = {.type = s->buf_type, .count = desired_video_buffers, .memory = V4L2_MEMORY_MMAP};
    *code = s->ioctl_f(s->fd, VIDIOC_REQBUFS, &req) < 0 ? AVERROR(errno) : 0;
    *count = req.count;
    return true;
}

bool ff_vc_attach(uint64_t h, uint64_t count, uint64_t *code)
{
    struct video_data *s = capture_state(h);
    V4CapturePool *p = av_mallocz(sizeof(*p));
    *code = AVERROR(ENOMEM);
    if (!p) return true;
    if (ff_mutex_init(&p->lock, NULL)) {
        av_free(p);
        return true;
    }
    p->data = av_calloc(count, sizeof(*p->data));
    p->length = av_calloc(count, sizeof(*p->length));
    if (!p->data || !p->length) {
        free_capture_pool(NULL, (void *)p);
        return true;
    }
    s->pool_ref = av_buffer_create((void *)p, sizeof(*p), free_capture_pool, NULL, 0);
    if (!s->pool_ref) {
        free_capture_pool(NULL, (void *)p);
        return true;
    }
    p->device = s;
    p->unmap = s->munmap_f;
    p->count = count;
    s->buffers = count;
    atomic_store(&s->buffers_queued, 0);
    *code = 0;
    return true;
}

bool ff_vc_query(uint64_t h, uint64_t index, uint64_t *code, uint64_t *planes,
                 uint64_t *size, uint64_t *expected, uint64_t *offset)
{
    struct video_data *s = capture_state(h);
    V4CaptureBuffer entry = {0};
    struct v4l2_buffer *buf = &capture_buffer(&entry,s,index)->value;
    *code = s->ioctl_f(s->fd, VIDIOC_QUERYBUF, buf) < 0 ? AVERROR(errno) : 0;
    *planes = s->multiplanar ? buf->length : 1;
    *size = s->multiplanar ? entry.planes[0].length : buf->length;
    *offset = s->multiplanar ? entry.planes[0].m.mem_offset : buf->m.offset;
    *expected = s->frame_size;
    return true;
}

bool ff_vc_map(uint64_t h, uint64_t i, uint64_t size, uint64_t offset, uint64_t *code)
{
    struct video_data *s = capture_state(h);
    V4CapturePool *p = capture_pool(s);
    void *data = s->mmap_f(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED, s->fd, offset);
    if (data == MAP_FAILED) {
        *code = AVERROR(errno);
        return true;
    }
    p->data[i] = data;
    p->length[i] = size;
    p->mapped++;
    *code = 0;
    return true;
}

bool ff_vc_release_pool(uint64_t h)
{
    struct video_data *s = capture_state(h);
    V4CapturePool *p = capture_pool(s);
    ff_mutex_lock(&p->lock);
    p->device = NULL;
    ff_mutex_unlock(&p->lock);
    av_buffer_unref(&s->pool_ref);
    return true;
}

bool ff_vc_cancel(uint64_t h) { return ff_vc_release_pool(h); }

bool ff_vc_queue(uint64_t h, uint64_t index, uint64_t *code)
{
    *code = capture_enqueue(capture_state(h), index);
    return true;
}

bool ff_vc_stream_on(uint64_t h, uint64_t *code)
{
    struct video_data *s = capture_state(h);
    enum v4l2_buf_type type = s->buf_type;
    *code = s->ioctl_f(s->fd, VIDIOC_STREAMON, &type) < 0 ? AVERROR(errno) : 0;
    return true;
}

bool ff_vc_stream_off(uint64_t h)
{
    struct video_data *s = capture_state(h);
    V4CapturePool *p = capture_pool(s);
    ff_mutex_lock(&p->lock);
    p->device = NULL;
    enum v4l2_buf_type type = s->buf_type;
    s->ioctl_f(s->fd, VIDIOC_STREAMOFF, &type);
    ff_mutex_unlock(&p->lock);
    return true;
}

static int mmap_init(AVFormatContext *ctx)
{
    uint64_t code;
    return vive_v4cap_map((uintptr_t)ctx, AVERROR(ENOMEM), AVERROR_PATCHWELCOME, &code) ? (int)code : AVERROR_BUG;
}

static int mmap_start(AVFormatContext *ctx)
{
    struct video_data *s = ctx->priv_data;
    uint64_t code;
    return vive_v4cap_start((uintptr_t)ctx, s->buffers, &code) ? (int)code : AVERROR_BUG;
}
