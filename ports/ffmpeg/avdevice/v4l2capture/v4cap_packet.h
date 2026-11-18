/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct {
    AVFormatContext *ctx;
    AVPacket *pkt;
    V4CaptureBuffer buf;
} V4CaptureItem;

static V4CaptureItem *capture_item(uint64_t h) { return (void *)(uintptr_t)h; }

bool ff_vc_dequeue(uint64_t h, uint64_t *code)
{
    V4CaptureItem *i = capture_item(h);
    struct video_data *s = i->ctx->priv_data;
    *code = s->ioctl_f(s->fd, VIDIOC_DQBUF, &i->buf.value) < 0 ? AVERROR(errno) : 0;
    return true;
}

bool ff_vc_frame(uint64_t h, uint64_t *index, uint64_t *count, uint64_t *used,
                 uint64_t *bad, uint64_t *capacity, uint64_t *expected, uint64_t *variable)
{
    V4CaptureItem *i = capture_item(h);
    struct video_data *s = i->ctx->priv_data;
    struct v4l2_buffer *buf = &i->buf.value;
    V4CapturePool *p = capture_pool(s);
    *index = buf->index;
    *count = p->count;
    *capacity = buf->index < p->count ? p->length[buf->index] : 0;
    *used = s->multiplanar ? i->buf.planes[0].bytesused : buf->bytesused;
#ifdef V4L2_BUF_FLAG_ERROR
    *bad = !!(buf->flags & V4L2_BUF_FLAG_ERROR);
#else
    *bad = 0;
#endif
    *expected = s->frame_size;
    *variable = i->ctx->video_codec_id == AV_CODEC_ID_CPIA;
    return true;
}

bool ff_vc_claim(uint64_t h, uint64_t *queued)
{
    struct video_data *s = capture_item(h)->ctx->priv_data;
    *queued = atomic_fetch_sub(&s->buffers_queued, 1) - 1;
    return true;
}

bool ff_vc_learn(uint64_t h, uint64_t used)
{
    struct video_data *s = capture_item(h)->ctx->priv_data;
    s->frame_size = used;
    return true;
}

bool ff_vc_copy(uint64_t h, uint64_t bytes, uint64_t *code)
{
    V4CaptureItem *i = capture_item(h);
    V4CapturePool *p = capture_pool(i->ctx->priv_data);
    int ret = av_new_packet(i->pkt, bytes);
    if (ret >= 0) memcpy(i->pkt->data, p->data[i->buf.value.index], bytes);
    *code = ret;
    return true;
}

bool ff_vc_lend(uint64_t h, uint64_t bytes, uint64_t *code)
{
    V4CaptureItem *i = capture_item(h);
    struct video_data *s = i->ctx->priv_data;
    V4CapturePool *p = capture_pool(s);
    V4PacketLease *lease = av_malloc(sizeof(*lease));
    *code = AVERROR(ENOMEM);
    if (!lease) return true;
    lease->pool_ref = av_buffer_ref(s->pool_ref);
    if (!lease->pool_ref) {
        av_free(lease);
        return true;
    }
    lease->index = i->buf.value.index;
    AVBufferRef *data = av_buffer_create(p->data[lease->index], bytes, release_capture_packet, lease, 0);
    if (!data) {
        av_buffer_unref(&lease->pool_ref);
        av_free(lease);
        return true;
    }
    i->pkt->buf = data;
    i->pkt->data = data->data;
    i->pkt->size = bytes;
    *code = 0;
    return true;
}

bool ff_vc_requeue(uint64_t h, uint64_t *code)
{
    V4CaptureItem *i = capture_item(h);
    *code = capture_enqueue(i->ctx->priv_data, i->buf.value.index);
    return true;
}

bool ff_vc_discard(uint64_t h) { av_packet_unref(capture_item(h)->pkt); return true; }

bool ff_vc_stamp(uint64_t h)
{
    V4CaptureItem *i = capture_item(h);
    struct timeval stamp = i->buf.value.timestamp;
    i->pkt->pts = stamp.tv_sec * INT64_C(1000000) + stamp.tv_usec;
    convert_timestamp(i->ctx, &i->pkt->pts);
    return true;
}

static int v4l2_read_packet(AVFormatContext *ctx, AVPacket *pkt)
{
    struct video_data *s = ctx->priv_data;
    V4CaptureItem i = {.ctx = ctx, .pkt = pkt};
    pkt->size = 0;
    capture_buffer(&i.buf,s,0);
    uint64_t code;
    return vive_v4cap_packet((uintptr_t)&i, AVERROR(EINTR), AVERROR(EINVAL), &code) ? (int)code : AVERROR_BUG;
}

static int v4l2_read_close(AVFormatContext *ctx)
{
    struct video_data *s = ctx->priv_data;
    vive_v4cap_close((uintptr_t)ctx);
    ff_timefilter_destroy(s->timefilter);
    s->close_f(s->fd);
    return 0;
}
