/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Drive the registered FFmpeg codecs with the real MPP frame/packet ABI.
 * The device sits behind MppApi. This test supplies its responses and a DRM
 * descriptor, so it also runs on Linux workers without a Rockchip VPU.
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <rockchip/rk_mpi.h>
#include <rockchip/mpp_buffer.h>
#include "libavcodec/avcodec.h"
#include "libavutil/hwcontext_drm.h"
#include "libavutil/log.h"

static int fault, fail_used, sequence, pending, change, ended, dma;
static int64_t last_pts;
static unsigned sessions, visible, held, opened, ended_packets;
static int dev, group;
static void word(uint64_t v) { if (fwrite(&v, sizeof(v), 1, stdout) != 1) abort(); }
static int refuses(int point) { if (fault == point && !fail_used) { fail_used = 1; return 1; } return 0; }

static MPP_RET reset(MppCtx ctx) { word(0x525354); pending = ended = 0; change = 1; return refuses(17) ? MPP_NOK : MPP_OK; }
static MPP_RET control(MppCtx h, MpiCmd op, MppParam arg)
{
    word(op);
    switch (op) {
    case MPP_SET_OUTPUT_BLOCK: word(*(RK_S32 *)arg); return refuses(4) ? MPP_NOK : MPP_OK;
    case MPP_SET_OUTPUT_BLOCK_TIMEOUT: word(*(RK_S64 *)arg); return refuses(5) ? MPP_NOK : MPP_OK;
    case MPP_DEC_SET_EXT_BUF_GROUP: return refuses(7) ? MPP_NOK : MPP_OK;
    case MPP_DEC_GET_STREAM_COUNT: *(RK_S32 *)arg = pending ? 4 : (sequence & 1 ? 3 : 0); return refuses(9) ? MPP_NOK : MPP_OK;
    default: return MPP_OK;
    }
}
static MPP_RET put(MppCtx h, MppPacket p)
{
    size_t n = mpp_packet_get_length(p);
    word(0x505554); word(n); word(mpp_packet_get_pts(p)); word(mpp_packet_get_eos(p));
    if (n && fwrite(mpp_packet_get_pos(p), 1, n, stdout) != n) abort();
    if (refuses(10)) return MPP_ERR_BUFFER_FULL;
    if (refuses(11)) return MPP_NOK;
    if (mpp_packet_get_eos(p)) { ended = 1; ended_packets++; }
    else { last_pts = mpp_packet_get_pts(p); pending++; }
    return MPP_OK;
}
static MPP_RET get(MppCtx h, MppFrame *out)
{
    *out = NULL;
    if (refuses(12)) return MPP_NOK;
    if (refuses(13)) return MPP_ERR_TIMEOUT;
    if ((!pending && !ended) || mpp_frame_init(out) != MPP_OK) return MPP_ERR_TIMEOUT;
    MppFrame f = *out;
    int width = sequence > 3 ? 76 : 58, height = sequence > 3 ? 50 : 42;
    mpp_frame_set_width(f, width); mpp_frame_set_height(f, height);
    mpp_frame_set_hor_stride(f, 96); mpp_frame_set_ver_stride(f, 64);
    mpp_frame_set_fmt(f, MPP_FMT_YUV420SP); mpp_frame_set_pts(f, last_pts);
    mpp_frame_set_color_range(f, MPP_FRAME_RANGE_JPEG); mpp_frame_set_color_primaries(f, MPP_FRAME_PRI_BT709);
    mpp_frame_set_color_trc(f, MPP_FRAME_TRC_BT709); mpp_frame_set_colorspace(f, MPP_FRAME_SPC_BT709);
    mpp_frame_set_mode(f, sequence & 1 ? MPP_FRAME_FLAG_TOP_FIRST : MPP_FRAME_FLAG_DEINTERLACED);
    if (change) { mpp_frame_set_info_change(f, 1); change = 0; }
    else if (pending) {
        pending--; sequence++;
        if (sequence == 4) change = 1;
        if (refuses(14)) mpp_frame_set_discard(f, 1);
        if (refuses(15)) mpp_frame_set_errinfo(f, 1);
    } else mpp_frame_set_eos(f, 1);
    return MPP_OK;
}
static MppApi api = { .decode_put_packet = put, .decode_get_frame = get, .control = control, .reset = reset };
MPP_RET __wrap_mpp_check_support_format(MppCtxType t, MppCodingType c)
{ word(t); word(c); return refuses(1) ? MPP_NOK : MPP_OK; }
MPP_RET __wrap_mpp_create(MppCtx *h, MppApi **p)
{ if (refuses(2)) return MPP_NOK; *h = &dev; *p = &api; return MPP_OK; }
MPP_RET __wrap_mpp_init(MppCtx h, MppCtxType t, MppCodingType c)
{ word(t); word(c); return refuses(3) ? MPP_NOK : MPP_OK; }
MPP_RET __wrap_mpp_destroy(MppCtx h) { word(0x444553); return MPP_OK; }
MPP_RET __wrap_mpp_buffer_group_get(MppBufferGroup *g, MppBufferType t, MppBufferMode m, const char *tag, const char *caller)
{ word(t); word(m); if (refuses(6)) return MPP_NOK; *g = &group; return MPP_OK; }
MPP_RET __wrap_mpp_buffer_group_put(MppBufferGroup g) { word(0x475250); return MPP_OK; }
MPP_RET __wrap_mpp_buffer_group_limit_config(MppBufferGroup g, size_t n, RK_S32 count)
{ word(n); word(count); return refuses(8) ? MPP_NOK : MPP_OK; }
MppBuffer __wrap_mpp_frame_get_buffer(MppFrame f) { return fault == 16 && sequence == 2 ? NULL : &dev; }
int __wrap_mpp_buffer_get_fd_with_caller(MppBuffer b, const char *caller) { return dma; }
size_t __wrap_mpp_buffer_get_size_with_caller(MppBuffer b, const char *caller) { return 96 * 64 * 3 / 2; }

static int receive(AVCodecContext *c, AVFrame *f, AVFrame *keep)
{
    int r;
    while (!(r = avcodec_receive_frame(c, f))) {
        const AVDRMFrameDescriptor *d = (void *)f->data[0];
        word(f->width); word(f->height); word(f->pts); word(f->flags);
        word(f->color_range); word(f->colorspace); word(f->color_trc); word(f->color_primaries);
        word(d->nb_objects); word(d->objects[0].size); word(d->nb_layers);
        const AVDRMLayerDescriptor *l = d->layers;
        word(l->format); word(l->nb_planes);
        for (int i = 0; i < l->nb_planes; i++) {
            uint8_t sample;
            word(l->planes[i].object_index); word(l->planes[i].pitch); word(l->planes[i].offset);
            if (pread(d->objects[0].fd, &sample, 1, l->planes[i].offset) != 1) abort();
            word(sample);
        }
        if (!keep->buf[0]) { if (av_frame_ref(keep, f) < 0) abort(); held++; }
        visible++; av_frame_unref(f);
    }
    word(r);
    return r;
}
static void test(const char *name)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVPacket *p = av_packet_alloc(); AVFrame *f = av_frame_alloc(), *keep = av_frame_alloc();
    if (!codec || !c || !p || !f || !keep) abort();
    fail_used = pending = ended = sequence = 0; change = 1;
    c->width = 58; c->height = 42; c->thread_count = 1;
    int r = avcodec_open2(c, codec, NULL); word(fault); word(codec->id); word(r); sessions++;
    if (r >= 0) {
        opened++;
        for (int i = 0; i < 9; i++) {
            if (av_new_packet(p, 16) < 0) abort();
            memset(p->data, (uint8_t)(i+9),p->size); p->data[0] = p->data[1] = 0; p->data[2] = 1; p->data[3] = 0x65;
            p->pts = p->dts = 13 * i;
            r = avcodec_send_packet(c,p); word(r); av_packet_unref(p);
            receive(c, f, keep);
            if (i == 5 && fault == 17) avcodec_flush_buffers(c);
        }
        r = avcodec_send_packet(c,NULL); word(r); receive(c,f,keep);
    }
    avcodec_free_context(&c);
    if (keep->buf[0]) { const AVDRMFrameDescriptor *desc = (const void *)keep->data[0]; word(desc->objects[0].size); }
    av_frame_free(&keep); av_frame_free(&f); av_packet_free(&p);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    dma = memfd_create("rkmpp-drm", MFD_CLOEXEC);
    if (dma < 0 || ftruncate(dma, 96 * 64 * 3 / 2) || pwrite(dma,"Y",1,0) != 1 || pwrite(dma,"C",1,96*64) != 1) return 1;
    const char *names[] = { "h264_rkmpp", "hevc_rkmpp", "vp8_rkmpp", "vp9_rkmpp" };
    for (unsigned i = 0; i < sizeof(names)/sizeof(*names); i++)
        for (fault = 0; fault <= 17; fault++) test(names[i]);
    close(dma);
    fprintf(stderr,"sessions=%u opened=%u frames=%u held-after-close=%u drain-packets=%u\n",sessions,opened,visible,held,ended_packets);
    return !visible || !held || !ended_packets;
}
