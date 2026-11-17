/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_v4l2.h>
typedef struct {
    AVFormatContext *s;
    struct v4l2_format fmt;
} V4L2Output;

static V4L2Output *v4_output(uint64_t h) { return (void *)(uintptr_t)h; }
static V4L2Context *v4_output_state(uint64_t h) { return v4_output(h)->s->priv_data; }

bool ff_vive_v4l2_out_open(uint64_t h, uint64_t *status)
{
    AVFormatContext *ctx = v4_output(h)->s;
    V4L2Context *s = ctx->priv_data;
    s->fd = open(ctx->url, O_RDWR | ((ctx->flags & AVFMT_FLAG_NONBLOCK) ? O_NONBLOCK : 0));
    *status = s->fd < 0 ? AVERROR(errno) : 0;
    if (*status)
        av_log(ctx, AV_LOG_ERROR, "Unable to open V4L2 device '%s'\n", ctx->url);
    return true;
}

bool ff_vive_v4l2_out_streams(uint64_t h, uint64_t *count)
{
    *count = v4_output(h)->s->nb_streams;
    return true;
}

bool ff_vive_v4l2_out_stream(uint64_t h, uint64_t *video, uint64_t *raw, uint64_t *pixel, uint64_t *codec)
{
    AVCodecParameters *p = v4_output(h)->s->streams[0]->codecpar;
    *video = p->codec_type == AVMEDIA_TYPE_VIDEO;
    *raw = p->codec_id == AV_CODEC_ID_RAWVIDEO;
    *pixel = p->format;
    *codec = p->codec_id;
    return true;
}

bool ff_vive_v4l2_out_resolve(uint64_t pixel, uint64_t codec, uint64_t *format)
{
    *format = ff_fmt_ff2v4l((int)pixel, codec);
    return true;
}

static int v4_output_ioctl(V4L2Output *o, unsigned long request, const char *name)
{
    int fd = ((V4L2Context *)o->s->priv_data)->fd;
    if (ioctl(fd, request, &o->fmt) < 0) {
        int ret = AVERROR(errno);
        av_log(o->s, AV_LOG_ERROR, "%s: %s\n", name, av_err2str(ret));
        return ret;
    }
    return 0;
}

bool ff_vive_v4l2_out_get(uint64_t h, uint64_t *code)
{
    *code = v4_output_ioctl(v4_output(h), VIDIOC_G_FMT, "ioctl(VIDIOC_G_FMT)");
    return true;
}

bool ff_vive_v4l2_out_set(uint64_t h, uint64_t format, uint64_t *code)
{
    V4L2Output *o = v4_output(h);
    AVCodecParameters *p = o->s->streams[0]->codecpar;
    o->fmt.fmt.pix.width = p->width;
    o->fmt.fmt.pix.height = p->height;
    o->fmt.fmt.pix.pixelformat = format;
    o->fmt.fmt.pix.sizeimage = av_image_get_buffer_size(p->format, p->width, p->height, 1);
    *code = v4_output_ioctl(o, VIDIOC_S_FMT, "ioctl(VIDIOC_S_FMT)");
    return true;
}

bool ff_vive_v4l2_out_close(uint64_t h)
{
    close(v4_output_state(h)->fd);
    return true;
}

bool ff_vive_v4l2_out_write(uint64_t h, uint64_t packet, uint64_t *count)
{
    AVPacket *pkt = (void *)(uintptr_t)packet;
    ssize_t n = write(v4_output_state(h)->fd, pkt->data, pkt->size);
    *count = n < 0 ? AVERROR(errno) : n;
    return true;
}

static av_cold int write_header(AVFormatContext *s)
{
    V4L2Output o = {.s = s, .fmt.type = V4L2_BUF_TYPE_VIDEO_OUTPUT};
    uint64_t ret;
    return vive_v4l2_output_open((uintptr_t)&o, (int)AV_PIX_FMT_NONE, AVERROR(EINVAL), &ret) ? (int)ret : AVERROR_BUG;
}

static int write_packet(AVFormatContext *s, AVPacket *pkt)
{
    V4L2Output o = {.s = s};
    uint64_t ret;
    return vive_v4l2_output_frame((uintptr_t)&o, (uintptr_t)pkt, pkt->size, AVERROR(EIO), &ret) ? (int)ret : AVERROR_BUG;
}

static int write_trailer(AVFormatContext *s)
{
    V4L2Output o = {.s = s};
    uint64_t ret;
    return vive_v4l2_output_close((uintptr_t)&o, &ret) ? (int)ret : AVERROR_BUG;
}
