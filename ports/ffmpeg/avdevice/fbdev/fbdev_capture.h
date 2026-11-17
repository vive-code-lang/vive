/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fbdev_session.h>

static AVFormatContext *in_context(uint64_t h) { return (void *)(uintptr_t)h; }
static FBDevContext *in_state(uint64_t h) { return in_context(h)->priv_data; }
static FFViveFrameBuffer in_device(uint64_t h) { return VIVE_FB_SESSION(in_context(h), in_state(h), 0); }

bool ff_vive_fb_stream(uint64_t h, uint64_t *handle)
{
    AVStream *st = avformat_new_stream(in_context(h), NULL);
    if (st)
        avpriv_set_pts_info(st, 64, 1, 1000000);
    *handle = (uintptr_t)st;
    return true;
}

bool ff_vive_fb_in_connect(uint64_t h, uint64_t *status, uint64_t *format)
{
    FFViveFrameBuffer d = in_device(h);
    *status = ff_vive_fb_prepare(&d, format);
    return true;
}

bool ff_vive_fb_in_release(uint64_t h)
{
    FFViveFrameBuffer d = in_device(h);
    ff_vive_fb_release(&d);
    return true;
}

bool ff_vive_fb_dimensions(uint64_t h, uint64_t *width, uint64_t *height, uint64_t *bits)
{
    FBDevContext *d = in_state(h);
    *width = d->varinfo.xres;
    *height = d->varinfo.yres;
    *bits = d->varinfo.bits_per_pixel;
    return true;
}

bool ff_vive_fb_describe(uint64_t h, uint64_t handle, uint64_t pixel, uint64_t bytes, uint64_t row, uint64_t size)
{
    FBDevContext *d = in_state(h);
    AVStream *st = (void *)(uintptr_t)handle;
    d->width = d->varinfo.xres;
    d->height = d->varinfo.yres;
    d->bytes_per_pixel = bytes;
    d->frame_linesize = row;
    d->frame_size = size;
    d->time_frame = AV_NOPTS_VALUE;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_RAWVIDEO;
    st->codecpar->width = d->width;
    st->codecpar->height = d->height;
    st->codecpar->format = pixel;
    st->avg_frame_rate = d->framerate_q;
    st->codecpar->bit_rate = size * av_q2d(d->framerate_q) * 8;
    return true;
}

bool ff_vive_fb_schedule(uint64_t h, uint64_t *next, uint64_t *num, uint64_t *den, uint64_t *nonblock)
{
    FBDevContext *d = in_state(h);
    *next = d->time_frame;
    *num = d->framerate_q.num;
    *den = d->framerate_q.den;
    *nonblock = !!(in_context(h)->flags & AVFMT_FLAG_NONBLOCK);
    return true;
}

bool ff_vive_fb_clock(uint64_t *value) { *value = av_gettime_relative(); return true; }
bool ff_vive_fb_advance(uint64_t h, uint64_t value) { in_state(h)->time_frame = (int64_t)value; return true; }
bool ff_vive_fb_delay(uint64_t delay)
{
    struct timespec ts = {.tv_sec = delay / 1000000, .tv_nsec = delay % 1000000 * 1000};
    nanosleep(&ts, NULL);
    return true;
}

bool ff_vive_fb_allocate(uint64_t h, uint64_t p, uint64_t *code)
{
    *code = av_new_packet((void *)(uintptr_t)p, in_state(h)->frame_size);
    return true;
}

bool ff_vive_fb_in_refresh(uint64_t h)
{
    FFViveFrameBuffer d = in_device(h);
    ff_vive_fb_refresh(&d);
    return true;
}

bool ff_vive_fb_grab(uint64_t h, uint64_t p, uint64_t *valid, uint64_t *size)
{
    FBDevContext *d = in_state(h);
    AVPacket *pkt = (void *)(uintptr_t)p;
    pkt->pts = av_gettime();
    *size = d->frame_size;
    return vive_fbdev_copy(d->data, d->fixinfo.smem_len, pkt->data, pkt->size,
                           d->varinfo.xoffset, d->varinfo.yoffset, d->fixinfo.line_length,
                           0, 0, d->frame_linesize, d->width, d->height, d->bytes_per_pixel, valid);
}

bool ff_vive_fb_discard(uint64_t p) { av_packet_unref((void *)(uintptr_t)p); return true; }

static av_cold int fbdev_read_header(AVFormatContext *s)
{
    uint64_t ret;
    return vive_fbdev_input_open((uintptr_t)s, AVERROR(ENOMEM), AVERROR(EINVAL), &ret) ? (int)ret : AVERROR_BUG;
}

static int fbdev_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t ret;
    return vive_fbdev_input_packet((uintptr_t)s, (uintptr_t)pkt, AVERROR(EAGAIN), AVERROR(EINVAL), &ret)
        ? (int)ret : AVERROR_BUG;
}

static av_cold int fbdev_read_close(AVFormatContext *s)
{
    uint64_t ret;
    return vive_fbdev_input_close((uintptr_t)s, &ret) ? (int)ret : AVERROR_BUG;
}
