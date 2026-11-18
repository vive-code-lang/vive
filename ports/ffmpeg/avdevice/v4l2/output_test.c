/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavdevice/v4l2-common.h"
#include "libavdevice/avdevice.h"
#include "libavformat/mux.h"
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FD = 1023, W = 7, H = 3 };
static int opened, closed, requested, fail_open, write_mode;
static unsigned long fail_ioctl;
static struct v4l2_format sent;
static uint8_t frame[W*H*3];

static void require(int cond, const char *name)
{
    if (!cond) {
        fprintf(stderr, "V4L2 fixture failed: %s\n", name);
        exit(1);
    }
}

int __wrap_open(const char *path, int flags, ...)
{
    require(!strcmp(path, "virtual-output"), "private generated endpoint");
    if (fail_open) { errno = EACCES; return -1; }
    require((flags & O_ACCMODE) == O_RDWR && (flags & O_NONBLOCK), "open mode");
    opened++;
    return FD;
}
int __wrap_open64(const char *path, int flags, ...) { return __wrap_open(path, flags); }
int __real_close(int);
int __wrap_close(int fd)
{
    if (fd != FD) return __real_close(fd);
    closed++;
    return 0;
}

int __wrap_ioctl(int fd, unsigned long req, ...)
{
    require(fd == FD, "private ioctl");
    va_list args;
    va_start(args, req);
    struct v4l2_format *fmt = va_arg(args, struct v4l2_format *);
    va_end(args);
    require(fmt->type == V4L2_BUF_TYPE_VIDEO_OUTPUT, "output queue type");
    if (req == fail_ioctl) { errno = EBUSY; return -1; }
    if (req == VIDIOC_G_FMT) {
        fmt->fmt.pix.colorspace = V4L2_COLORSPACE_SRGB;
    } else {
        require(req == VIDIOC_S_FMT && fmt->fmt.pix.colorspace == V4L2_COLORSPACE_SRGB, "format retrieval and negotiation");
        sent = *fmt;
        requested++;
    }
    return 0;
}

ssize_t __real_write(int, const void *, size_t);
ssize_t __wrap_write(int fd, const void *data, size_t size)
{
    if (fd != FD) return __real_write(fd, data, size);
    require(size == sizeof(frame) && memcmp(data, frame, size) == 0, "one complete frame per syscall");
    if (write_mode == 1) { errno = EAGAIN; return -1; }
    if (write_mode == 2) return size - 3;
    return size;
}

static void formats(void)
{
    unsigned n = 0;
    for (const struct fmt_map *m = ff_fmt_conversion_table; m->codec_id; m++, n++) {
        printf("wire %08x %08x %08x %d %d\n", m->v4l2_fmt,
               ff_fmt_ff2v4l(m->ff_fmt, m->codec_id), ff_fmt_ff2v4l(m->ff_fmt, AV_CODEC_ID_NONE),
               ff_fmt_v4l2ff(m->v4l2_fmt, m->codec_id), ff_fmt_v4l2codec(m->v4l2_fmt));
    }
    require(n && ff_fmt_ff2v4l(AV_PIX_FMT_RGB24, AV_CODEC_ID_RAWVIDEO) == V4L2_PIX_FMT_RGB24 &&
            ff_fmt_v4l2codec(0xdeadbeef) == AV_CODEC_ID_NONE &&
            ff_fmt_v4l2ff(V4L2_PIX_FMT_RGB24, AV_CODEC_ID_MP3) == AV_PIX_FMT_NONE, "distinct missing and raw lookups");
    printf("%u registered pixel/codec rows\n", n);
}

static AVFormatContext *context(enum AVCodecID codec, int streams)
{
    AVFormatContext *s;
    require(avformat_alloc_output_context2(&s, NULL, "video4linux2", "virtual-output") == 0, "registration");
    s->flags |= AVFMT_FLAG_NONBLOCK;
    if (streams) {
        AVCodecParameters *p = avformat_new_stream(s, NULL)->codecpar;
        p->codec_type = codec == AV_CODEC_ID_PCM_S16LE ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
        p->codec_id = codec;
        p->format = AV_PIX_FMT_RGB24;
        p->width = W;
        p->height = H;
    }
    return s;
}

static void playback(enum AVCodecID codec, int mode)
{
    AVFormatContext *s = context(codec, 1);
    const FFOutputFormat *f = ffofmt(s->oformat);
    int before = requested;
    write_mode = mode;
    require(f->write_header(s) == 0 && requested == before+1, "header");
    require(sent.fmt.pix.width == W && sent.fmt.pix.height == H && sent.fmt.pix.sizeimage == sizeof(frame),
            "negotiated dimensions");
    require(sent.fmt.pix.pixelformat == (codec == AV_CODEC_ID_RAWVIDEO ? V4L2_PIX_FMT_RGB24 : V4L2_PIX_FMT_MJPEG),
            "codec and pixel format");
    for (size_t i = 0; i < sizeof(frame); i++) frame[i] = i * 61 + 17;
    AVPacket p = {.data = frame, .size = sizeof(frame)};
    int status = f->write_packet(s, &p);
    require(status == (mode == 2 ? AVERROR(EIO) : mode == 1 ? AVERROR(EAGAIN) : 0), "write status");
    f->write_trailer(s);
    avformat_free_context(s);
    printf("frame %08x %ux%u %u write %d\n", sent.fmt.pix.pixelformat, W, H, sent.fmt.pix.sizeimage, status);
}

static void refusal(enum AVCodecID codec, int streams, unsigned long fail, int expected, int leak_check)
{
    AVFormatContext *s = context(codec, streams);
    int start = opened-closed;
    fail_ioctl = fail;
    int ret = ffofmt(s->oformat)->write_header(s);
    require(ret == expected, "header refusal");
    if (leak_check)
        require(opened-closed == start, "file descriptor released on refusal");
    printf("refusal %d\n", ret);
    avformat_free_context(s);
    fail_ioctl = 0;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    avdevice_register_all();
    int checked = !strcmp(argv[1], "extended");
    if (checked) {
        playback(AV_CODEC_ID_RAWVIDEO,2);
    } else {
        formats();
        playback(AV_CODEC_ID_RAWVIDEO,0);
        playback(AV_CODEC_ID_MJPEG,0);
        playback(AV_CODEC_ID_RAWVIDEO,1);
    }
    refusal(AV_CODEC_ID_RAWVIDEO,0,0,AVERROR(EINVAL),checked);
    refusal(AV_CODEC_ID_PCM_S16LE,1,0,AVERROR(EINVAL),checked);
    refusal(AV_CODEC_ID_FFV1,1,0,AVERROR(EINVAL),checked);
    refusal(AV_CODEC_ID_RAWVIDEO,1,VIDIOC_G_FMT,AVERROR(EBUSY),checked);
    refusal(AV_CODEC_ID_RAWVIDEO,1,VIDIOC_S_FMT,AVERROR(EBUSY),checked);
    fail_open = 1;
    refusal(AV_CODEC_ID_RAWVIDEO,1,0,AVERROR(EACCES),checked);
    if (checked) require(opened == closed, "all descriptors released");
    return 0;
}
