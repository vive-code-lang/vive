/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "config.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"
#include "libswscale/rgb2rgb.h"

enum { RATE = 64, ROWS = 3, FILL = 0xcb };

static struct SwsContext *context(int w, int h)
{
    return sws_getContext(w,h,AV_PIX_FMT_YUV422P,w,h,AV_PIX_FMT_YUYV422,SWS_POINT,NULL,NULL,NULL);
}

static int tight(const char *kind, int direct)
{
    int side = !strcmp(kind,"guard-src");
    int alias = !strcmp(kind, "guard-alias");
    int w = side || alias ? 2 : 4, bytes = 2*w;
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if (base==MAP_FAILED || mprotect(base+page,page,PROT_NONE)) return 1;
    _Alignas(32) uint8_t yp[RATE], u[RATE], v[RATE], packed[RATE];
    uint8_t *y = side ? base+page-w : yp, *dst = side ? packed : base+page-bytes;
    if (alias) y=dst+2;
    const uint8_t *in[] = { y,u,v,NULL };
    uint8_t *out[] = { dst,NULL,NULL,NULL };
    int ss[] = { RATE,RATE,RATE,0 };
    int ds[] = { !strcmp(kind,"guard-dst") ? bytes : RATE,0,0,0 };
    memset(yp,0,sizeof(yp));memset(u,0,sizeof(u));memset(v,0,sizeof(v));memset(packed,FILL,sizeof(packed));
    for (int i=0;i<w;i++) y[i]=20+i;
    for (int i=0;i<w/2;i++) { u[i]=70+i;v[i]=90+i; }
    struct SwsContext *ctx = NULL;
    if (direct)
        yuv422ptoyuy2(y, u, v, dst, w, 1, ss[0], ss[1], ds[0]);
    else {
        ctx = context(w,1);
        if (!ctx || sws_scale(ctx,in,ss,0,1,out,ds)!=1) return 1;
    }
    for (int i=0;i<w/2;i++) {
        uint8_t expected[]={20+2*i,u[i],21+2*i,v[i]};
#if HAVE_BIGENDIAN && HAVE_FAST_64BIT
        if (w == 4) {
            int other = i ^ 1;
            expected[0] = v[other]; expected[1] = 21 + 2*other;
            expected[2] = u[other]; expected[3] = 20 + 2*other;
        }
#endif
        if (memcmp(dst+4*i,expected,4)) return 2;
    }
    sws_freeContext(ctx);munmap(base,2*page);
    return 0;
}

/* The last visible Y pair lies in the first group's output. */
static int folded(int padded, int direct)
{
    enum { width = 18, bytes = 2 * width };
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *memory = mmap(NULL, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0);
    if (memory == MAP_FAILED || mprotect(memory + page, page, PROT_NONE)) return 1;
    uint8_t *row = memory + page - (padded ? 128 : bytes);
    _Alignas(32) uint8_t u[64], v[64];
    for (int i = 0; i < (padded ? 128 : bytes); i++) row[i] = 9 + 7*i;
    for (int i = 0; i < 64; i++) { u[i] = 71 + i; v[i] = 111 - i; }
    if (direct) {
        yuv422ptoyuy2(row, u, v, row, width, 1, 64, 64, 64);
    } else {
        const uint8_t *src[] = { row, u, v, NULL };
        uint8_t *dst[] = { row, NULL, NULL, NULL };
        int ss[] = {64,64,64,0}, ds[] = {64,0,0,0};
        struct SwsContext *ctx = context(width, 1);
        if (!ctx || sws_scale(ctx, src, ss, 0, 1, dst, ds) != 1) return 1;
        sws_freeContext(ctx);
    }
    /* The bounded last pair consumes the Y bytes published by an earlier
     * group. A big-endian native 64-bit store would place the padded pair
     * before it, so the reference constructs just these four visible bytes. */
    int rc;
    if (padded) {
        uint8_t last[] = { row[width - 2], u[width / 2 - 1], row[width - 1], v[width / 2 - 1] };
        rc = fwrite(row, 1, bytes - 4, stdout) != bytes - 4 || fwrite(last, 1, 4, stdout) != 4;
    } else {
        rc = fwrite(row, 1, bytes, stdout) != bytes;
    }
    munmap(memory, 2*page);
    return rc;
}

/* A raw plane cannot lend the bytes preceding its first visible sample. */
static int raw_origin(void)
{
#if ARCH_PPC && HAVE_ALTIVEC
    if (av_get_cpu_flags() & AV_CPU_FLAG_ALTIVEC) {
        _Alignas(32) uint8_t y[48], u[32], v[32], out[32];
        for (int i = 0; i < 48; i++) y[i] = 15 + i;
        for (int i = 0; i < 32; i++) { u[i] = 65 + i; v[i] = 130 + i; }
        const uint8_t *planes[] = { y + 5, u + 3, v + 7, NULL };
        uint8_t *dest[] = { out, NULL, NULL, NULL };
        int ss[] = {32,16,16,0}, ds[] = {32,0,0,0};
        SwsContext *ctx = sws_getContext(16, 1, AV_PIX_FMT_YUV420P, 16, 1,
                                          AV_PIX_FMT_YUYV422, SWS_POINT, NULL, NULL, NULL);
        if (!ctx || sws_scale(ctx, planes, ss, 0, 1, dest, ds) != 1) return 1;
        sws_freeContext(ctx);
        for (int i = 0; i < 8; i++) {
            uint8_t expected[] = { y[5 + 2*i], u[3 + i], y[6 + 2*i], v[7 + i] };
            if (memcmp(out + 4*i, expected, 4)) return 2;
        }
    }
#endif
    return 0;
}

static int reversed_v(void)
{
    enum { w = 16, h = 3 };
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *mem = mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if (mem==MAP_FAILED || mprotect(mem+page,page,PROT_NONE)) return 1;
    _Alignas(32) uint8_t y[h][w], u[h][w/2], out[h][2*w];
    uint8_t *v=mem+page-w/2;
    const uint8_t *src[]={y[0],u[0],v,NULL};
    uint8_t *dst[]={out[0],NULL,NULL,NULL};
    int ss[]={w,w/2,-w/2,0}, ds[]={2*w,0,0,0};
    for (int row=0;row<h;row++) {
        memset(y[row],31+row,w);memset(u[row],64+row,w/2);memset(v-row*(w/2),91+row,w/2);
    }
    struct SwsContext *ctx=context(w,h);
    if (!ctx || sws_scale(ctx,src,ss,0,h,dst,ds)!=h) return 1;
    for (int row=0;row<h;row++) for (int pair=0;pair<w/2;pair++) {
        const uint8_t expected[]={31+row,64+row,31+row,91+row};
        if (memcmp(out[row]+4*pair,expected,4)) return 2;
    }
    sws_freeContext(ctx);munmap(mem,2*page);
    return 0;
}

static int padding(int backed, int reversed)
{
    const int w=reversed ? 16 : 3,h=ROWS;
    AVFrame *src=av_frame_alloc(), *dst=av_frame_alloc();
    struct SwsContext *ctx = backed == 2 ? sws_alloc_context() : context(w,h);
    if (ctx && backed == 2) ctx->flags=SWS_POINT;
    if (!src||!dst||!ctx) return 1;
    src->width=dst->width=w;src->height=dst->height=h;
    src->format=AV_PIX_FMT_YUV422P;dst->format=AV_PIX_FMT_YUYV422;
    if (av_frame_get_buffer(src,RATE)<0 || av_frame_get_buffer(dst,RATE)<0) return 1;
    for (int p=0;p<3;p++) for (int row=0;row<h;row++) for (int x=0;x<src->linesize[p];x++)
        src->data[p][row*src->linesize[p]+x]=(uint8_t)(17 + 61*p + 43*row + x);
    if (reversed) {
        AVBufferRef *buffer=av_frame_get_plane_buffer(src,2);
        if (src->data[2]+(2*h-1)*src->linesize[2] > buffer->data+buffer->size) return 1;
        for (int row=h;row<2*h-1;row++)
            memset(src->data[2]+row*src->linesize[2],111+row,src->linesize[2]);
        src->data[2]+=(h-1)*src->linesize[2];
        src->linesize[2] = -src->linesize[2];
    }
    for (int row=0;row<h;row++) memset(dst->data[0]+row*dst->linesize[0],FILL,dst->linesize[0]);
    int rc = backed ? sws_scale_frame(ctx,dst,src) :
        sws_scale(ctx,(const uint8_t *const *)src->data,src->linesize,0,h,dst->data,dst->linesize);
    if (rc<0) return 1;
    for (int row=0;row<h;row++) if (fwrite(dst->data[0]+row*dst->linesize[0],RATE,1,stdout)!=1) return 1;
    av_frame_free(&src);av_frame_free(&dst);sws_freeContext(ctx);
    return 0;
}

/* A full vector group reads the next aligned source vector even when its
 * lanes are unused. End the real row at a protected page and misalign the
 * destination by three bytes. The reference exposes extra source storage
 * and supplies native packing an aligned destination. */
static int altivec_edge(int reference)
{
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *map = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (map == MAP_FAILED || mprotect(map + page, page, PROT_NONE)) return 1;
    uint8_t *y = map + page - (reference ? 64 : 32);
    _Alignas(16) uint8_t u[32], v[32], storage[96], packed[64];
    for (int x = 0; x < 32; x++) { y[x] = 19 + 3*x; u[x] = 61+x; v[x] = 166-x; }
    memset(storage, FILL, sizeof(storage));
    const uint8_t *in[] = {y, u, v, NULL};
    uint8_t *out[] = {reference ? packed : storage + 3, NULL, NULL, NULL};
    int ss[] = {32, 16, 16, 0}, ds[] = {64, 0, 0, 0};
    SwsContext *c = sws_getContext(32, 1, AV_PIX_FMT_YUV420P, 32, 1, AV_PIX_FMT_YUYV422, SWS_POINT, NULL, NULL, NULL);
    if (!c || sws_scale(c, in, ss, 0, 1, out, ds) != 1) return 1;
    if (reference) memcpy(storage + 3, packed, 64);
    sws_freeContext(c);
    munmap(map, 2 * page);
    return fwrite(storage, sizeof(storage), 1, stdout) != 1;
}

int main(int argc,char **argv)
{
    if (argc!=3) return 1;
    if (!strcmp(argv[2], "altivec-edge")) return altivec_edge(0);
    if (!strcmp(argv[2], "altivec-reference")) return altivec_edge(1);
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    ff_sws_rgb2rgb_init();
    int direct = !strncmp(argv[2], "private-", 8);
    const char *mode = argv[2] + (direct ? 8 : 0);
    if (!strcmp(mode, "raw-origin")) return raw_origin();
    if (!strcmp(mode, "fold-reference")) return folded(1, direct);
    if (!strcmp(mode, "fold-guard")) return folded(0, direct);
    if (!strcmp(argv[2],"raw-padding")) return padding(0,0);
    if (!strcmp(argv[2],"frame-padding")) return padding(1,0);
    if (!strcmp(argv[2],"graph-padding")) return padding(2,0);
    if (!strcmp(argv[2],"frame-reversed-v")) return padding(1,1);
    if (!strcmp(argv[2],"graph-reversed-v")) return padding(2,1);
    if (!strcmp(argv[2],"guard-v")) return reversed_v();
    return tight(mode, direct);
}
