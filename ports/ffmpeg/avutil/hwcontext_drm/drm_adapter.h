/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_hwdrm.h"
#define DRM_PTR(t, x) ((t *)(uintptr_t)(x))
#define DRM_ADDR(x) ((uint64_t)(uintptr_t)(x))
#define CTX(x) DRM_PTR(AVHWFramesContext, x)
#define FRAME(x) DRM_PTR(AVFrame, x)
#define DESC(x) DRM_PTR(const AVDRMFrameDescriptor, x)
#define MAP(x) DRM_PTR(ViveDRMMapping, x)

typedef struct ViveDRMMapping {
    int count, access;
    int fd[AV_DRM_MAX_PLANES];
    void *address[AV_DRM_MAX_PLANES];
    size_t length[AV_DRM_MAX_PLANES];
} ViveDRMMapping;

static void drm_device_free(AVHWDeviceContext *ctx)
{
    av_assert0(vive_drm_device_drop(DRM_ADDR(ctx)));
}
static void drm_unmap_frame(AVHWFramesContext *ctx, HWMapDescriptor *map)
{
    av_assert0(vive_drm_release(DRM_ADDR(map->priv)));
}

bool ff_vive_drm_open(uint64_t ctx, uint64_t path, uint64_t *fd, uint64_t *error)
{
    AVDRMDeviceContext *d = DRM_PTR(AVHWDeviceContext, ctx)->hwctx;
    d->fd = open(DRM_PTR(const char, path), O_RDWR);
    *fd = (int64_t)d->fd;
    *error = (int64_t)AVERROR(errno);
    return true;
}

bool ff_vive_drm_fd(uint64_t ctx, uint64_t *fd)
{
    AVDRMDeviceContext *d = DRM_PTR(AVHWDeviceContext, ctx)->hwctx;
    *fd = (int64_t)d->fd;
    return true;
}

bool ff_vive_drm_version(uint64_t fd, uint64_t *info)
{
    *info = DRM_ADDR(drmGetVersion((int)fd));
    return true;
}

bool ff_vive_drm_reject_device(uint64_t ctx, uint64_t path)
{
    av_log(DRM_PTR(AVHWDeviceContext, ctx), AV_LOG_ERROR,
           "Failed to get version information from %s: probably not a DRM device?\n", DRM_PTR(const char, path));
    return true;
}

bool ff_vive_drm_opened(uint64_t ctx, uint64_t path, uint64_t info)
{
    drmVersionPtr v = DRM_PTR(drmVersion, info);
    av_log(DRM_PTR(AVHWDeviceContext, ctx), AV_LOG_VERBOSE, "Opened DRM device %s: driver %s version %d.%d.%d.\n",
           DRM_PTR(const char, path), v->name, v->version_major, v->version_minor, v->version_patchlevel);
    return true;
}

bool ff_vive_drm_free_version(uint64_t info)
{
    drmFreeVersion(DRM_PTR(drmVersion, info));
    return true;
}

bool ff_vive_drm_close(uint64_t fd)
{
    close((int)fd);
    return true;
}

bool ff_vive_drm_own_fd(uint64_t ctx)
{
    DRM_PTR(AVHWDeviceContext, ctx)->free = drm_device_free;
    return true;
}

bool ff_vive_drm_pool_buffer(uint64_t ctx, uint64_t frame, uint64_t *ref)
{
    AVFrame *f = FRAME(frame);
    f->buf[0] = av_buffer_pool_get(CTX(ctx)->pool);
    *ref = DRM_ADDR(f->buf[0]);
    return true;
}

bool ff_vive_drm_publish_frame(uint64_t ctx, uint64_t frame, uint64_t format)
{
    AVFrame *f = FRAME(frame);
    f->data[0] = f->buf[0]->data;
    f->format = format;
    f->width = CTX(ctx)->width;
    f->height = CTX(ctx)->height;
    return true;
}

bool ff_vive_drm_new_formats(uint64_t count, uint64_t *array)
{
    *array = DRM_ADDR(av_malloc_array(count, sizeof(enum AVPixelFormat)));
    return true;
}

bool ff_vive_drm_publish_formats(uint64_t result, uint64_t array, uint64_t first, uint64_t last)
{
    enum AVPixelFormat *list = DRM_PTR(enum AVPixelFormat, array);
    list[0] = (enum AVPixelFormat)first;
    list[1] = (enum AVPixelFormat)last;
    *DRM_PTR(enum AVPixelFormat *, result) = list;
    return true;
}

bool ff_vive_drm_new_record(uint64_t *map)
{
    *map = DRM_ADDR(av_mallocz(sizeof(ViveDRMMapping)));
    return true;
}

bool ff_vive_drm_free_record(uint64_t map)
{
    av_free(MAP(map));
    return true;
}

bool ff_vive_drm_descriptor(uint64_t frame, uint64_t *desc, uint64_t *objects, uint64_t *layers)
{
    const AVDRMFrameDescriptor *d = (const AVDRMFrameDescriptor *)FRAME(frame)->data[0];
    *desc = DRM_ADDR(d);
    *objects = (int64_t)d->nb_objects;
    *layers = (int64_t)d->nb_layers;
    return true;
}

bool ff_vive_drm_object(uint64_t desc, uint64_t i, uint64_t *fd, uint64_t *extent)
{
    const AVDRMObjectDescriptor *o = DESC(desc)->objects + i;
    *fd = (int64_t)o->fd;
    *extent = o->size;
    return true;
}

bool ff_vive_drm_map_fd(uint64_t fd, uint64_t extent, uint64_t flags, uint64_t *address, uint64_t *code)
{
    uint64_t prot;
    void *p;
    av_assert0(vive_drm_access(flags, PROT_READ, PROT_WRITE, &prot));
    p = mmap(NULL, extent, (int)prot, MAP_SHARED, (int)fd, 0);
    *address = DRM_ADDR(p);
    *code = p == MAP_FAILED ? (int64_t)AVERROR(errno) : 0;
    return true;
}

bool ff_vive_drm_map_error(uint64_t ctx, uint64_t fd, uint64_t code)
{
    av_log(CTX(ctx), AV_LOG_ERROR, "Failed to map DRM object %d to memory: %d.\n", (int)fd, -(int)code);
    return true;
}

bool ff_vive_drm_remember(uint64_t map, uint64_t i, uint64_t address, uint64_t length, uint64_t fd)
{
    MAP(map)->address[i] = DRM_PTR(void, address);
    MAP(map)->length[i] = length;
    MAP(map)->fd[i] = (int)fd;
    return true;
}

bool ff_vive_drm_region(uint64_t map, uint64_t i, uint64_t *address, uint64_t *length, uint64_t *fd)
{
    const ViveDRMMapping *m = MAP(map);
    *address = DRM_ADDR(m->address[i]);
    *length = m->length[i];
    *fd = (int64_t)m->fd[i];
    return true;
}

bool ff_vive_drm_keep(uint64_t map, uint64_t count, uint64_t access)
{
    MAP(map)->count = count;
    MAP(map)->access = access;
    return true;
}

bool ff_vive_drm_saved(uint64_t map, uint64_t *count, uint64_t *access)
{
    *count = MAP(map)->count;
    *access = MAP(map)->access;
    return true;
}

bool ff_vive_drm_sync(uint64_t fd, uint64_t access, uint64_t end)
{
#if HAVE_LINUX_DMA_BUF_H
    uint64_t dir;
    struct dma_buf_sync s;
    av_assert0(vive_drm_access(access, DMA_BUF_SYNC_READ, DMA_BUF_SYNC_WRITE, &dir));
    s.flags = dir | (end ? DMA_BUF_SYNC_END : DMA_BUF_SYNC_START);
    ioctl((int)fd, DMA_BUF_IOCTL_SYNC, &s);
#endif
    return true;
}

bool ff_vive_drm_unmap(uint64_t addr, uint64_t length)
{
    munmap(DRM_PTR(void, addr), length);
    return true;
}

bool ff_vive_drm_plane_count(uint64_t desc, uint64_t layer, uint64_t *n)
{
    *n = (int64_t)DESC(desc)->layers[layer].nb_planes;
    return true;
}

bool ff_vive_drm_plane(uint64_t desc, uint64_t layer, uint64_t i, uint64_t *object, uint64_t *offset, uint64_t *pitch)
{
    const AVDRMPlaneDescriptor *p = DESC(desc)->layers[layer].planes + i;
    *object = (int64_t)p->object_index;
    *offset = (int64_t)p->offset;
    *pitch = (int64_t)p->pitch;
    return true;
}

bool ff_vive_drm_put_plane(uint64_t frame, uint64_t i, uint64_t address, uint64_t pitch)
{
    FRAME(frame)->data[i] = DRM_PTR(uint8_t, address);
    FRAME(frame)->linesize[i] = (int)pitch;
    return true;
}

bool ff_vive_drm_copy_size(uint64_t dst, uint64_t src)
{
    FRAME(dst)->width = FRAME(src)->width;
    FRAME(dst)->height = FRAME(src)->height;
    return true;
}

bool ff_vive_drm_attach(uint64_t dst, uint64_t src, uint64_t map, uint64_t *code)
{
    AVFrame *f = FRAME(src);
    *code = (int64_t)ff_hwframe_map_create(f->hw_frames_ctx, FRAME(dst), f, drm_unmap_frame, MAP(map));
    return true;
}

bool ff_vive_drm_frame_dims(uint64_t frame, uint64_t *width, uint64_t *height, uint64_t *format)
{
    *width = (int64_t)FRAME(frame)->width;
    *height = (int64_t)FRAME(frame)->height;
    *format = (int64_t)FRAME(frame)->format;
    return true;
}

bool ff_vive_drm_context_dims(uint64_t ctx, uint64_t *width, uint64_t *height, uint64_t *format)
{
    *width = (int64_t)CTX(ctx)->width;
    *height = (int64_t)CTX(ctx)->height;
    *format = (int64_t)CTX(ctx)->sw_format;
    return true;
}

bool ff_vive_drm_set_format(uint64_t frame, uint64_t format)
{
    FRAME(frame)->format = format;
    return true;
}

bool ff_vive_drm_new_frame(uint64_t *frame)
{
    *frame = DRM_ADDR(av_frame_alloc());
    return true;
}

bool ff_vive_drm_free_frame(uint64_t frame)
{
    AVFrame *f = FRAME(frame);
    av_frame_free(&f);
    return true;
}

bool ff_vive_drm_copy_pixels(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (int64_t)av_frame_copy(FRAME(dst), FRAME(src));
    return true;
}

bool ff_vive_drm_copy_props(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (int64_t)av_frame_copy_props(FRAME(dst), FRAME(src));
    return true;
}

static int drm_device_create(AVHWDeviceContext *ctx, const char *device, AVDictionary *opts, int flags)
{
    uint64_t rc;
    av_assert0(vive_drm_device_create(DRM_ADDR(ctx), DRM_ADDR(device), AVERROR(EINVAL), &rc));
    return (int)rc;
}
static int drm_get_buffer(AVHWFramesContext *ctx, AVFrame *frame)
{
    uint64_t rc;
    av_assert0(vive_drm_buffer(DRM_ADDR(ctx), DRM_ADDR(frame), AV_PIX_FMT_DRM_PRIME, AVERROR(ENOMEM), &rc));
    return (int)rc;
}
static int drm_transfer_get_formats(AVHWFramesContext *ctx, enum AVHWFrameTransferDirection dir,
                                    enum AVPixelFormat **formats)
{
    uint64_t rc;
    av_assert0(vive_drm_formats(DRM_ADDR(ctx), DRM_ADDR(formats), (int64_t)AV_PIX_FMT_NONE, AVERROR(ENOMEM), &rc));
    return (int)rc;
}
static int drm_transfer(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, unsigned upload)
{
    uint64_t rc;
    av_assert0(vive_drm_transfer(DRM_ADDR(ctx), DRM_ADDR(dst), DRM_ADDR(src), upload,
                                 AV_DRM_MAX_PLANES, AVERROR(EINVAL), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
static int drm_transfer_data_from(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src)
{
    return drm_transfer(ctx, dst, src, 0);
}
static int drm_transfer_data_to(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src)
{
    return drm_transfer(ctx, dst, src, 1);
}
static int drm_map_from(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, int flags)
{
    uint64_t rc;
    av_assert0(vive_drm_map_from(DRM_ADDR(ctx), DRM_ADDR(dst), DRM_ADDR(src), flags, AV_DRM_MAX_PLANES,
                                 (int64_t)AV_PIX_FMT_NONE, AVERROR(ENOSYS), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
#undef DRM_PTR
#undef DRM_ADDR
#undef CTX
#undef FRAME
#undef DESC
#undef MAP
