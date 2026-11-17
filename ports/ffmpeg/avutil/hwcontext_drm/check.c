/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise the registered Linux DRM backend with real, CPU-mappable files. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "config.h"
#if HAVE_LINUX_DMA_BUF_H
#include <linux/dma-buf.h>
#include <sys/ioctl.h>
#endif
#include "libavutil/avutil.h"
#include "libavutil/buffer.h"
#include "libavutil/dict.h"
#include "libavutil/frame.h"
#include "libavutil/hwcontext.h"
#include "libavutil/hwcontext_drm.h"
#include "libavutil/mem.h"

enum { W = 8, H = 5, SIZE = 4096 };
struct pool_state { int created, released, split, inverted; };
static void need(int ok) { if (!ok) abort(); }
static void event(const char *key, int a, int b, int c) { printf("%s %d %d %d\n", key, a, b, c); }

static int map_count(void)
{
    int n = 0; char line[512];
    FILE *f = fopen("/proc/self/maps","r");
    need(f != NULL);
    while (fgets(line, sizeof(line), f)) n += strstr(line, "memfd:vive-drm-api") != NULL;
    fclose(f);
    return n;
}
static void descriptor_drop(void *opaque, uint8_t *data)
{
    struct pool_state *s = opaque;
    AVDRMFrameDescriptor *d = (AVDRMFrameDescriptor *)data;
    for (int i = 0; i < d->nb_objects; i++) close(d->objects[i].fd);
    s->released++;
    av_free(d);
}
static AVBufferRef *descriptor_alloc(void *opaque, size_t bytes)
{
    struct pool_state *s = opaque;
    AVDRMFrameDescriptor *d = av_mallocz(bytes);
    uint8_t initial[SIZE];
    need(d != NULL);
    s->created++;
    d->nb_objects = 2;
    for (int i = 0; i < d->nb_objects; i++) {
        int fd = memfd_create("vive-drm-api", MFD_CLOEXEC);
        need(fd >= 0 && ftruncate(fd, SIZE) == 0);
        d->objects[i].fd = fd;
        d->objects[i].size = SIZE;
        for (int j = 0; j < SIZE; j++) initial[j] = i * 91 + j * 13;
        need(pwrite(fd, initial, SIZE, 0) == SIZE);
    }
    const AVDRMPlaneDescriptor planes[] = {
        { .object_index=1, .offset=33, .pitch=16 },
        { .object_index=0, .offset=300, .pitch=s->inverted ? -8 : 8 },
        { .object_index=1, .offset=530, .pitch=9 },
    };
    d->nb_layers = s->split ? 3 : 1;
    for (int i = 0; i < 3; i++) {
        AVDRMLayerDescriptor *layer = &d->layers[s->split ? i : 0];
        layer->format = s->split ? MKTAG('R','8',' ',' ') : MKTAG('Y','U','1','2');
        layer->planes[layer->nb_planes++] = planes[i];
    }
    return av_buffer_create((uint8_t *)d, bytes, descriptor_drop, s, 0);
}
static void pixels(const AVFrame *f)
{
    printf("image %d %d %d\n", f->format, f->width, f->height);
    for (int p=0; p<3; p++) {
        int w=p ? (f->width+1)/2 : f->width;
        int h=p ? (f->height+1)/2 : f->height;
        for (int y=0; y<h; y++)
            for (int x=0; x<w; x++)
                printf("%02x", f->data[p][(ptrdiff_t)y*f->linesize[p]+x]);
        putchar('\n');
    }
}
static void failed_maps(AVFrame *hw)
{
    AVDRMFrameDescriptor *d = (AVDRMFrameDescriptor *)hw->data[0];
    int fd=d->objects[1].fd;
    for (int mode=0; mode<4; mode++) {
        AVFrame *dst = av_frame_alloc();
        need(dst != NULL);
        if (mode==0) dst->format=AV_PIX_FMT_BGRA;
        if (mode==1) d->objects[1].fd=-1;
        if (mode==2) av_max_alloc(1);
        if (mode==3) av_max_alloc(128);
        int rc=av_hwframe_map(dst,hw,AV_HWFRAME_MAP_READ);
        av_max_alloc(INT_MAX);
        d->objects[1].fd=fd;
        event("refused",mode,rc,map_count());
        event("remaining",dst->buf[0]!=NULL,av_buffer_get_ref_count(hw->buf[0]),dst->format);
        av_frame_free(&dst);
    }
}

static void exercise(AVBufferRef *dev, int split, int inverted)
{
    struct pool_state s = { .split=split, .inverted=inverted };
    AVBufferRef *ref = av_hwframe_ctx_alloc(dev);
    AVHWFramesContext *ctx = (AVHWFramesContext *)ref->data;
    AVBufferPool *pool = av_buffer_pool_init2(sizeof(AVDRMFrameDescriptor), &s, descriptor_alloc, NULL);
    AVFrame *hw = av_frame_alloc(), *soft = av_frame_alloc(), *map = av_frame_alloc(), *held;
    enum AVPixelFormat mark = AV_PIX_FMT_NONE, *formats=&mark;
    int rc;
    need(ref && pool && hw && soft && map);
    ctx->format = AV_PIX_FMT_DRM_PRIME; ctx->sw_format = AV_PIX_FMT_YUV420P;
    ctx->width = W; ctx->height = H; ctx->pool = pool; ctx->initial_pool_size=2;
    need(av_hwframe_ctx_init(ref)==0 && av_hwframe_get_buffer(ref,hw,0)==0);
    printf("pool %d %d %d %d\n",s.created,hw->format,hw->width,hw->height);
    for (int dir=0;dir<2;dir++) {
        need(av_hwframe_transfer_get_formats(ref,dir,&formats,0)==0);
        event("formats",dir,formats[0],formats[1]);
        av_free(formats); formats=&mark;
    }
    av_max_alloc(1);
    rc=av_hwframe_transfer_get_formats(ref,AV_HWFRAME_TRANSFER_DIRECTION_FROM,&formats,0);
    av_max_alloc(INT_MAX);
    event("format-refusal",rc,formats==&mark,0);
    AVDRMFrameDescriptor *d=(AVDRMFrameDescriptor*)hw->data[0];
#if HAVE_LINUX_DMA_BUF_H
    struct dma_buf_sync probe={.flags=DMA_BUF_SYNC_START|DMA_BUF_SYNC_READ};
    errno=0;rc=ioctl(d->objects[0].fd,DMA_BUF_IOCTL_SYNC,&probe);
    event("memfd-sync",rc,errno==ENOTTY,0);
#endif
    hw->pts=173; hw->color_range=AVCOL_RANGE_JPEG;
    need(av_dict_set(&hw->metadata,"source","drm",0)==0);
    failed_maps(hw);
    need(av_hwframe_map(map,hw,0)==0);
    event("no-access",map_count(),map->width,map->height);
    av_frame_unref(map);
    need(av_hwframe_map(map,hw,AV_HWFRAME_MAP_READ|AV_HWFRAME_MAP_WRITE)==0);
    event("mapped",map_count(),map->pts,map->color_range);
    need(av_dict_get(map->metadata,"source",NULL,0)!=NULL);
    event("strides",map->linesize[0],map->linesize[1],map->linesize[2]);
    pixels(map);
    map->data[1][0]=0xd1;
    uint8_t check;
    need(pread(d->objects[0].fd,&check,1,300)==1 && check==0xd1);
    av_frame_unref(map);
    need(map_count()==0);
    need(av_hwframe_transfer_data(soft,hw,0)==0);
    pixels(soft);
    soft->width=W-2; soft->height=H-1;
    for(int p=0;p<3;p++){
        int n=p?(soft->width+1)/2:soft->width, rows=p?(soft->height+1)/2:soft->height;
        for(int i=0;i<rows;i++) memset(soft->data[p]+(ptrdiff_t)i*soft->linesize[p],0x40+p+i,n);
    }
    need(av_hwframe_transfer_data(hw,soft,0)==0);
    soft->width=W+1;
    int upload=av_hwframe_transfer_data(hw,soft,0);
    int download=av_hwframe_transfer_data(soft,hw,0);
    event("oversized",upload,download,map_count());
    av_frame_free(&soft);
    need(av_hwframe_map(map,hw,AV_HWFRAME_MAP_READ)==0);
    held=av_frame_clone(map); need(held!=NULL);
    av_frame_free(&map);
    av_frame_free(&hw);
    av_buffer_unref(&ref);
    av_buffer_pool_uninit(&pool);
    event("held",map_count(),s.created,s.released);
    pixels(held);
    av_frame_free(&held);
    event("released",map_count(),s.created,s.released);
    need(map_count()==0 && s.created==s.released);
}
int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    AVBufferRef *dev=NULL;
    int missing=av_hwdevice_ctx_create(&dev,AV_HWDEVICE_TYPE_DRM,"/dev/vive-no-such-drm-node",NULL,0);
    int ordinary=av_hwdevice_ctx_create(&dev,AV_HWDEVICE_TYPE_DRM,"/dev/null",NULL,0);
    event("device-errors",missing,ordinary,dev!=NULL);
    dev=av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_DRM);need(dev!=NULL);
    AVHWDeviceContext *d=(AVHWDeviceContext*)dev->data;
    ((AVDRMDeviceContext*)d->hwctx)->fd=-1;
    need(av_hwdevice_ctx_init(dev)==0);
    exercise(dev,0,0);
    exercise(dev,1,1);
    av_buffer_unref(&dev);
    return ferror(stdout);
}
