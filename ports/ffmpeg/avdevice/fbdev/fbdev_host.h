/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <sys/mman.h>
#include <fbdev_session.h>
#include "libavutil/avstring.h"

static FFViveFrameBuffer *fb_session(uint64_t h) { return (void *)(uintptr_t)h; }

enum AVPixelFormat ff_get_pixfmt_from_fb_varinfo(struct fb_var_screeninfo *v)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE, AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA, AV_PIX_FMT_ARGB,
        AV_PIX_FMT_ABGR, AV_PIX_FMT_RGB24, AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB565,
    };
    uint64_t kind;
    return vive_fbdev_pixel(v->bits_per_pixel, v->red.offset, v->green.offset,
                            v->blue.offset, &kind) ? formats[kind] : AV_PIX_FMT_NONE;
}

const char *ff_fbdev_default_device(void)
{
    const char *name = getenv("FRAMEBUFFER");
    return name ? name : "/dev/fb0";
}

bool ff_vive_fb_open_fd(uint64_t h, uint64_t *code)
{
    FFViveFrameBuffer *d = fb_session(h);
    const char *name = d->s->url[0] ? d->s->url : ff_fbdev_default_device();
    int flags = d->output ? O_RDWR : O_RDONLY | ((d->s->flags & AVFMT_FLAG_NONBLOCK) ? O_NONBLOCK : 0);
    *d->fd = avpriv_open(name, flags);
    *code = *d->fd < 0 ? AVERROR(errno) : 0;
    if (*d->fd < 0)
        av_log(d->s, AV_LOG_ERROR, "Could not open framebuffer device '%s': %s\n", name, av_err2str((int)*code));
    return true;
}

static int fb_query(const FFViveFrameBuffer *d, int fixed)
{
    if (fixed)
        return ioctl(*d->fd, FBIOGET_FSCREENINFO, d->fix);
    struct fb_var_screeninfo v;
    if (ioctl(*d->fd, FBIOGET_VSCREENINFO, &v) < 0)
        return -1;
    *d->var = v;
    return 0;
}

bool ff_vive_fb_info(uint64_t h, uint64_t fixed, uint64_t *code)
{
    FFViveFrameBuffer *d = fb_session(h);
    *code = fb_query(d, fixed) < 0 ? AVERROR(errno) : 0;
    if (*code)
        av_log(d->s, AV_LOG_ERROR, "FBIOGET_%cSCREENINFO: %s\n", fixed ? 'F' : 'V', av_err2str((int)*code));
    return true;
}

bool ff_vive_fb_format(uint64_t h, uint64_t *format)
{
    FFViveFrameBuffer *d = fb_session(h);
    *format = (int)ff_get_pixfmt_from_fb_varinfo(d->var);
    if ((int)*format == AV_PIX_FMT_NONE)
        av_log(d->s, AV_LOG_ERROR, "Framebuffer pixel format not supported.\n");
    return true;
}

bool ff_vive_fb_map(uint64_t h, uint64_t *code)
{
    FFViveFrameBuffer *d = fb_session(h);
    *d->mapped = mmap(NULL, d->fix->smem_len, d->output ? PROT_WRITE : PROT_READ, MAP_SHARED, *d->fd, 0);
    *code = *d->mapped == MAP_FAILED ? AVERROR(errno) : 0;
    if (*code)
        av_log(d->s, AV_LOG_ERROR, "Error in mmap(): %s\n", av_err2str((int)*code));
    return true;
}

bool ff_vive_fb_unmap(uint64_t h)
{
    FFViveFrameBuffer *d = fb_session(h);
    munmap(*d->mapped, d->fix->smem_len);
    return true;
}

bool ff_vive_fb_close_fd(uint64_t h) { close(*fb_session(h)->fd); return true; }

int ff_vive_fb_prepare(FFViveFrameBuffer *d, uint64_t *format)
{
    uint64_t ret;
    return vive_fbdev_open((uintptr_t)d, AVERROR(EINVAL), &ret, format) ? (int)ret : AVERROR_BUG;
}

void ff_vive_fb_release(FFViveFrameBuffer *d) { vive_fbdev_close((uintptr_t)d); }

void ff_vive_fb_refresh(FFViveFrameBuffer *d)
{
    if (fb_query(d, 0) < 0)
        av_log(d->s, AV_LOG_WARNING, "Error refreshing variable info: %s\n", av_err2str(AVERROR(errno)));
}

typedef struct {
    AVDeviceInfoList *list;
    AVDeviceInfo *candidate;
    const char *default_name;
    struct fb_fix_screeninfo fixed;
    char path[12];
} FBList;

static FBList *fb_list(uint64_t h) { return (void *)(uintptr_t)h; }

bool ff_vive_fb_list_open(uint64_t job, uint64_t index, uint64_t *value)
{
    FBList *l = fb_list(job);
    snprintf(l->path, sizeof(l->path), "/dev/fb%u", (unsigned)index);
    int fd = avpriv_open(l->path, O_RDWR);
    if (fd < 0 && errno != ENOENT)
        av_log(NULL, AV_LOG_ERROR, "Could not open framebuffer device '%s': %s\n", l->path, av_err2str(AVERROR(errno)));
    *value = fd;
    return true;
}

bool ff_vive_fb_list_query(uint64_t job, uint64_t fd, uint64_t fixed, uint64_t *ok)
{
    struct fb_var_screeninfo v;
    *ok = fixed ? ioctl((int)fd, FBIOGET_FSCREENINFO, &fb_list(job)->fixed) == 0
                : ioctl((int)fd, FBIOGET_VSCREENINFO, &v) == 0;
    return true;
}

bool ff_vive_fb_list_new(uint64_t h, uint64_t *ok)
{
    FBList *l = fb_list(h);
    l->candidate = av_mallocz(sizeof(*l->candidate));
    *ok = l->candidate != NULL;
    return true;
}

bool ff_vive_fb_list_describe(uint64_t h, uint64_t *ok)
{
    FBList *l = fb_list(h);
    l->candidate->device_name = av_strdup(l->path);
    l->candidate->device_description = av_strndup(l->fixed.id, sizeof(l->fixed.id));
    *ok = l->candidate->device_name && l->candidate->device_description;
    return true;
}

bool ff_vive_fb_list_publish(uint64_t h, uint64_t *status)
{
    FBList *l = fb_list(h);
    int ret = av_dynarray_add_nofree(&l->list->devices, &l->list->nb_devices, l->candidate);
    if (ret >= 0) {
        if (l->default_name && !strcmp(l->path, l->default_name)) {
            l->list->default_device = l->list->nb_devices - 1;
            l->default_name = NULL;
        }
        l->candidate = NULL;
    }
    *status = ret;
    return true;
}

bool ff_vive_fb_list_drop(uint64_t h)
{
    FBList *l = fb_list(h);
    av_freep(&l->candidate->device_name);
    av_freep(&l->candidate->device_description);
    av_freep(&l->candidate);
    return true;
}

bool ff_vive_fb_list_close(uint64_t fd) { close((int)fd); return true; }

int ff_fbdev_get_device_list(AVDeviceInfoList *list)
{
    FBList l = {.list = list, .default_name = ff_fbdev_default_device()};
    uint64_t ret;
    if (!list)
        return AVERROR(EINVAL);
    return vive_fbdev_list((uintptr_t)&l, AVERROR(ENOMEM), &ret) ? (int)ret : AVERROR_BUG;
}
