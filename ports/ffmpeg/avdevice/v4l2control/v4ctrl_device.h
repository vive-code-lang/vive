/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_v4ctrl.h>

static AVFormatContext *v4_context(uint64_t h) { return (void *)(uintptr_t)h; }
static struct video_data *v4_state(uint64_t h) { return v4_context(h)->priv_data; }

#define V4_DRIVER(prefix) do {                  \
    s->open_f = prefix ## open;                 \
    s->close_f = prefix ## close;               \
    s->dup_f = prefix ## dup;                   \
    s->ioctl_f = prefix ## ioctl;               \
    s->read_f = prefix ## read;                 \
    s->mmap_f = prefix ## mmap;                 \
    s->munmap_f = prefix ## munmap;             \
} while (0)

bool ff_vctrl_driver(uint64_t h, uint64_t *code)
{
    struct video_data *s = v4_state(h);
    *code = 0;
    if (s->use_libv4l2) {
#if CONFIG_LIBV4L2
        V4_DRIVER(v4l2_);
#else
        av_log(v4_context(h), AV_LOG_ERROR, "libavdevice is not built with libv4l2 support.\n");
        *code = AVERROR(EINVAL);
#endif
    } else {
        V4_DRIVER();
    }
    return true;
}
#undef V4_DRIVER

bool ff_vctrl_open(uint64_t h, uint64_t path, uint64_t *fd)
{
    AVFormatContext *ctx = v4_context(h);
    const char *name = (void *)(uintptr_t)path;
    int flags = O_RDWR | (ctx->flags & AVFMT_FLAG_NONBLOCK ? O_NONBLOCK : 0);
    int result = v4_state(h)->open_f(name, flags, 0);
    *fd = result < 0 ? AVERROR(errno) : result;
    if (result < 0)
        av_log(ctx, AV_LOG_ERROR, "Cannot open video device %s: %s\n", name, av_err2str((int)*fd));
    return true;
}

bool ff_vctrl_caps(uint64_t h, uint64_t fd, uint64_t *status, uint64_t *caps,
                   uint64_t *single, uint64_t *multi, uint64_t *stream)
{
    struct v4l2_capability cap = {0};
    *status = v4_state(h)->ioctl_f(fd, VIDIOC_QUERYCAP, &cap) < 0 ? AVERROR(errno) : 0;
#ifdef V4L2_CAP_DEVICE_CAPS
    *caps = cap.capabilities & V4L2_CAP_DEVICE_CAPS ? cap.device_caps : cap.capabilities;
#else
    *caps = cap.capabilities;
#endif
    *single = V4L2_CAP_VIDEO_CAPTURE;
    *multi = V4L2_CAP_VIDEO_CAPTURE_MPLANE;
    *stream = V4L2_CAP_STREAMING;
    return true;
}

bool ff_vctrl_queue_type(uint64_t h, uint64_t multi)
{
    struct video_data *s = v4_state(h);
    s->multiplanar = multi;
    s->buf_type = multi ? V4L2_BUF_TYPE_VIDEO_CAPTURE_MPLANE : V4L2_BUF_TYPE_VIDEO_CAPTURE;
    return true;
}

bool ff_vctrl_close_fd(uint64_t h, uint64_t fd) { v4_state(h)->close_f(fd); return true; }

static int device_open(AVFormatContext *ctx, const char *path)
{
    uint64_t ret;
    return vive_v4ctrl_device((uintptr_t)ctx, (uintptr_t)path, AVERROR(ENODEV), AVERROR(ENOSYS), &ret)
        ? (int)ret : AVERROR_BUG;
}

/* The native standard/frame-size queries share the selected driver vtable. */
#define v4l2_open   s->open_f
#define v4l2_close  s->close_f
#define v4l2_dup    s->dup_f
#define v4l2_ioctl  s->ioctl_f
#define v4l2_read   s->read_f
#define v4l2_mmap   s->mmap_f
#define v4l2_munmap s->munmap_f
