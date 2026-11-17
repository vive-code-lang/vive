/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/buffer.h"
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libswscale/swscale_internal.h"
#include "../test_picture.h"

static int retired;
static unsigned retire_order;
static void notify(void *opaque, uint8_t *p)
{
    retired++;
    if (opaque) retire_order = retire_order * 10 + *(int *)opaque;
    av_free(p);
}

static void observe(SwsContext *ctx)
{
    SwsInternal *c = sws_internal(ctx);
    if (!c || !c->frame_src) abort();
    AVBufferRef *b = av_buffer_create(av_malloc(1), 1, notify, NULL, 0);
    if (!b) abort();
    c->frame_src->opaque_ref = b;
}

static SwsContext *configured(int sw, int sh, int dw, int dh, enum AVPixelFormat sf,
                              enum AVPixelFormat df, int flags, int threads)
{
    SwsContext *c = sws_alloc_context();
    if (!c) abort();
    c->src_w = sw; c->src_h = sh; c->dst_w = dw; c->dst_h = dh;
    c->src_format = sf; c->dst_format = df;
    c->flags = flags; c->threads = threads;
    return c;
}

/* Include pointer identity relationships, not process-specific addresses. */
static void snapshot(const char *label, SwsContext *p)
{
    int *a = NULL, *b = NULL, sr = 17, dr = 19, bright = 23, contrast = 29, sat = 31;
    int code = sws_getColorspaceDetails(p, &a, &sr, &b, &dr, &bright, &contrast, &sat);
    printf("%s rc=%d sr=%d dr=%d bcs=%d,%d,%d", label, code, sr, dr, bright, contrast, sat);
    if (p) {
        SwsInternal *c = sws_internal(p), *leaf = c;
        while (leaf && leaf->nb_slice_ctx)
            leaf = sws_internal(leaf->slice_ctx[0]);
        printf(" dims=%d,%d,%d,%d fmt=%d,%d flags=%d threads=%d/%d legacy=%d frames=%d%d",
               p->src_w, p->src_h, p->dst_w, p->dst_h, p->src_format, p->dst_format, p->flags,
               p->threads, c->nb_slice_ctx, c->is_legacy_init, !!c->frame_src, !!c->frame_dst);
        printf(" depth=%d,%d stages=%d%d%d tmp=%d matrices=%d%d",
               c->srcFormatBpp, c->dstFormatBpp, !!c->cascaded_context[0],
               !!c->cascaded_context[1], !!c->cascaded_context[2], !!c->cascaded_tmp[0][0],
               leaf && a == leaf->srcColorspaceTable, leaf && b == leaf->dstColorspaceTable);
        for (int i = 0; a && b && i < 4; i++) printf(" %d/%d", a[i], b[i]);
    }
    putchar('\n');
}

static void empty_context(void)
{
    av_max_alloc(1);
    SwsContext *p = sws_alloc_context();
    av_max_alloc(SIZE_MAX);
    printf("refused bare allocation %d\n", !!p);
    sws_free_context(&p);
    p = sws_alloc_context();
    if (!p) abort();
    printf("bare defaults flags=%d threads=%d geometry=%dx%d/%dx%d params=%016" PRIx64 "/%016" PRIx64
           " format=%d/%d dither=%d blend=%d\n", p->flags,p->threads,p->src_w,p->src_h,p->dst_w,p->dst_h,
           av_double2int(p->scaler_params[0]),av_double2int(p->scaler_params[1]),
           p->src_format,p->dst_format,p->dither,p->alpha_blend);
    sws_free_context(&p);
}

static void cache_case(void)
{
    double zero[] = { 0, 0 }, signed_zero[] = { -0.0, 0 }, nan[] = { NAN, 0 };
    const double *param[] = { NULL, NULL, zero, signed_zero, nan, nan, NULL, NULL, NULL };
    int w[] = { 20,20,20,20,20,20,17,18,19 };
    int flags[] = { SWS_POINT,SWS_POINT,SWS_POINT,SWS_POINT,SWS_POINT,SWS_POINT,SWS_POINT,
                    SWS_BICUBIC | SWS_POINT,SWS_POINT };
    SwsContext *p = NULL;
    SwsFilter *v = sws_getDefaultFilter(1, 1, 0, 0, 0, 0, 0);
    if (!v) abort();
    for (int i = 0; i < 9; i++) {
        uintptr_t before = (uintptr_t)p;
        int last = retired;
        p = sws_getCachedContext(p, w[i], 12, AV_PIX_FMT_YUV420P, 16, 8, AV_PIX_FMT_YUV420P,
                                 flags[i], i == 1 ? v : NULL, i == 1 ? v : NULL, param[i]);
        printf("cache %d valid=%d reused=%d disposed=%d param=%016" PRIx64 "\n", i, !!p,
               !!p && before == (uintptr_t)p, retired-last, p ? av_double2int(p->scaler_params[0]) : 0);
        if (p && (uintptr_t)p != before) observe(p);
        if (i == 0) {
            p->dst_v_chr_pos = 155;
        } else if (p) {
            printf("copied chroma position=%d\n", p->dst_v_chr_pos);
        }
    }
    av_max_alloc(1);
    int old = retired;
    p = sws_getCachedContext(p, 25, 16, AV_PIX_FMT_GRAY8, 8, 8, AV_PIX_FMT_GRAY8,
                             SWS_BILINEAR, NULL, NULL, NULL);
    av_max_alloc(SIZE_MAX);
    printf("cache no memory valid=%d disposed=%d\n", !!p, retired-old);
    sws_free_context(&p);
    sws_freeFilter(v);
    snapshot("null getter", NULL);
}

static void active_frames(void)
{
    SwsContext *p = sws_getContext(16,12,AV_PIX_FMT_YUV420P,12,8,AV_PIX_FMT_YUV420P,
                                   SWS_BICUBIC,NULL,NULL,NULL);
    AVFrame *source = sws_test_picture(AV_PIX_FMT_YUV420P,16,12,0,0);
    AVFrame *target = sws_test_picture(AV_PIX_FMT_YUV420P,12,8,0,1);
    int ids[2] = {1,2}, old = retired;
    source->opaque_ref = av_buffer_create(av_malloc(1),1,notify,&ids[0],0);
    target->opaque_ref = av_buffer_create(av_malloc(1),1,notify,&ids[1],0);
    if (!p || !source->opaque_ref || !target->opaque_ref) abort();
    int ret = sws_frame_start(p,target,source);
    av_frame_free(&source); av_frame_free(&target);
    if (ret < 0) abort();
    ret = sws_send_slice(p,0,6);
    uintptr_t before = (uintptr_t)p;
    p = sws_getCachedContext(p,16,12,AV_PIX_FMT_YUV420P,12,8,AV_PIX_FMT_YUV420P,
                             SWS_BICUBIC,NULL,NULL,NULL);
    printf("active sent=%d reused=%d prematurely released=%d\n",ret,(uintptr_t)p==before,retired-old);
    sws_free_context(&p);
    printf("active closed=%d releases=%d order=%u\n",!p,retired-old,retire_order);
}

static void render(SwsContext *p, int sf, int df)
{
    AVFrame *a = sws_test_picture(sf, 16, 12, 0, 0);
    AVFrame *b = sws_test_picture(df, 12, 8, 0, 1);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(df);
    int n = sws_scale(p,(const uint8_t *const *)a->data,a->linesize,0,12,b->data,b->linesize);
    printf("matrix pixels rows=%d ", n);
    for (int plane=0; n>0 && plane<av_pix_fmt_count_planes(df); plane++) {
        int sub = (plane==1||plane==2) ? desc->log2_chroma_h : 0;
        int active = av_image_get_linesize(df,12,plane);
        for(int y=0;y<AV_CEIL_RSHIFT(n,sub);y++)
            for(int x=0;x<active;x++) printf("%02x",b->data[plane][y*b->linesize[plane]+x]);
    }
    putchar('\n');
    av_frame_free(&a); av_frame_free(&b);
}

static void matrix_case(int sf, int df, int threads, int init)
{
    SwsContext *p = configured(16, 12, 12, 8, sf, df, SWS_BICUBIC, threads);
    int start = init ? sws_init_context(p, NULL, NULL) : 0;
    printf("matrix %d/%d threads=%d init=%d start=%d\n", sf, df, threads, init, start);
    if (start < 0) { sws_freeContext(p); return; }
    const int *a = sws_getCoefficients(SWS_CS_ITU601), *b = sws_getCoefficients(SWS_CS_ITU709);
    int code = sws_setColorspaceDetails(p, a, 1, a, 0, -777, 64281, 66747);
    printf("same set=%d\n", code);
    snapshot("first", p);
    code = sws_setColorspaceDetails(p, a, 0, b, 1, 223, 66123, 60123);
    printf("matrix set=%d\n", code);
    snapshot("updated", p);
    if (init && code >= 0) render(p,sf,df);
    int *left, *right, sr, dr, br, ct, sat;
    if (sws_getColorspaceDetails(p, &left, &sr, &right, &dr, &br, &ct, &sat) == 0) {
        left[2] ^= 0x42;
        code = sws_setColorspaceDetails(p, right, sr, left, dr, br, ct, sat);
        printf("swap=%d\n", code);
        snapshot("live input pointers", p);
        code = sws_getColorspaceDetails(p, &left, &p->dst_range, &right, &p->src_range,
                                        &br, &ct, &sat);
        printf("aliased outputs=%d ranges=%d,%d\n", code, p->src_range, p->dst_range);
    }
    sws_free_context(&p);
    printf("cleared=%d\n", !p);
}

static void validation(void)
{
    const int sizes[][2] = {{-2,8},{0,9},{7,8},{8,9},{13,15}};
    const int modes[] = {0, SWS_FAST_BILINEAR, SWS_POINT | SWS_BICUBIC};
    for (int i=0;i<5;i++) for (int k=0;k<3;k++) {
        SwsContext *p = configured(sizes[i][0], 8, sizes[i][1], 7, AV_PIX_FMT_GRAY8,
                                   AV_PIX_FMT_GRAY8, modes[k], 1);
        int ret = sws_init_context(p, NULL, NULL);
        printf("validate %d %d ret=%d flags=%d\n", i,k,ret,p->flags);
        sws_freeContext(p);
    }
    for (int ed=0;ed<2;ed++) {
        SwsContext *p = configured(39,18,17,11,AV_PIX_FMT_RGB24,AV_PIX_FMT_RGB8,SWS_POINT,3);
        if (ed) p->dither = SWS_DITHER_ED;
        int ret = sws_init_context(p,NULL,NULL);
        printf("threaded %d ret=%d\n", ed, ret);
        snapshot("thread owners",p);
        sws_freeContext(p);
    }
    const int pairs[][2]={{AV_PIX_FMT_VAAPI,AV_PIX_FMT_GRAY8},{AV_PIX_FMT_GRAY8,AV_PIX_FMT_VAAPI},
                          {AV_PIX_FMT_RGB48LE,AV_PIX_FMT_RGB48BE},{AV_PIX_FMT_XYZ12LE,AV_PIX_FMT_XYZ12BE}};
    for (int i=0;i<4;i++) {
        SwsContext *p=configured(16,12,16,12,pairs[i][0],pairs[i][1],SWS_POINT,1);
        int ret=sws_init_context(p,NULL,NULL);
        printf("format admission %d/%d rc=%d flags=%d\n",pairs[i][0],pairs[i][1],ret,p->flags);
        sws_freeContext(p);
    }
}

static void partial(void)
{
    const size_t limits[] = {1, 1024, SIZE_MAX};
    const int *a = sws_getCoefficients(SWS_CS_ITU601), *b = sws_getCoefficients(SWS_CS_ITU709);
    for (int i=0;i<3;i++) {
        SwsContext *p=configured(8,8,8,8,AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P,SWS_POINT,1);
        av_max_alloc(limits[i]);
        int ret=sws_setColorspaceDetails(p,a,0,b,1,123,65536,64000);
        av_max_alloc(SIZE_MAX);
        printf("partial stage %d ret=%d\n", i,ret);
        snapshot("published after allocation",p);
        sws_freeContext(p);
    }
    SwsContext *p=configured(8,8,12,8,AV_PIX_FMT_GRAY8,AV_PIX_FMT_GRAY8,SWS_POINT,2);
    av_max_alloc(1);
    int ret = sws_init_context(p,NULL,NULL);
    av_max_alloc(SIZE_MAX);
    printf("frame allocation ret=%d\n",ret);
    snapshot("partial initialization",p);
    sws_freeContext(p);
    const int sizes[][4]={{8,6,16,12},{12,6,9,8},{16,12,8,6}};
    for (int i=0;i<3;i++) {
        p=configured(sizes[i][0],sizes[i][1],sizes[i][2],sizes[i][3],
                     AV_PIX_FMT_YUV444P,AV_PIX_FMT_YUV420P,SWS_BICUBIC,1);
        ret=sws_setColorspaceDetails(p,a,0,b,1,73,65536,65536);
        SwsContext *first=sws_internal(p)->cascaded_context[0], *second=sws_internal(p)->cascaded_context[1];
        printf("cascade grids %d ret=%d first=%dx%d second=%dx%d\n",i,ret,
               first?first->dst_w:0,first?first->dst_h:0,second?second->src_w:0,second?second->src_h:0);
        sws_freeContext(p);
    }
}

/* The log callback runs immediately before the public setter allocates a
 * slice's intermediate. Reject different requests on successive slices. */
static size_t per_slice[2];
static int slice_calls;
static void slice_failure(void *ctx, int level, const char *fmt, va_list ap)
{
    if (strstr(fmt,"YUV color matrix differs") && slice_calls < 2)
        av_max_alloc(per_slice[slice_calls++]);
}

static void threaded_failure(void)
{
    const int *a=sws_getCoefficients(SWS_CS_ITU601), *b=sws_getCoefficients(SWS_CS_ITU709);
    const size_t settings[][2]={{1,SIZE_MAX},{SIZE_MAX,1},{1024,1},{1,1024}};
    for (int i=0;i<4;i++) {
        SwsContext *p=configured(8,8,8,8,AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P,SWS_POINT,2);
        if (sws_init_context(p,NULL,NULL)<0) abort();
        per_slice[0]=settings[i][0]; per_slice[1]=settings[i][1]; slice_calls=0;
        av_log_set_level(AV_LOG_VERBOSE);
        av_log_set_callback(slice_failure);
        int ret=sws_setColorspaceDetails(p,a,0,b,1,0,65536,65536);
        av_max_alloc(SIZE_MAX);
        av_log_set_level(AV_LOG_QUIET); av_log_set_callback(av_log_default_callback);
        printf("thread failures %d ret=%d visits=%d",i,ret,slice_calls);
        SwsInternal *root=sws_internal(p);
        for(int j=0;j<root->nb_slice_ctx;j++) {
            SwsInternal *slice=sws_internal(root->slice_ctx[j]);
            printf(" %d%d/%d",!!slice->cascaded_context[0],!!slice->cascaded_context[1],
                   !!slice->cascaded_tmp[0][0]);
        }
        putchar('\n');
        sws_freeContext(p);
    }
}

static void rgb_coefficients(void)
{
    SwsContext *p=configured(8,8,8,8,AV_PIX_FMT_RGB24,AV_PIX_FMT_YUV444P,SWS_POINT,1);
    SwsInternal *c=sws_internal(p);
    const int *canonical=sws_getCoefficients(SWS_CS_DEFAULT);
    for(int sample=0;sample<20;sample++) {
        int custom[4];
        memcpy(custom,sws_getCoefficients(sample%11),sizeof(custom));
        if(sample>=11) {
            custom[0] += 83*sample; custom[1] -= 41*sample;
            custom[2] -= 97*sample; custom[3] += 23*sample;
            if(sample&1) custom[0] = -custom[0];
        }
        memset(c->input_rgb2yuv_table,0xa5,sizeof(c->input_rgb2yuv_table));
        int code=sws_setColorspaceDetails(p,canonical,0,custom,sample&1,sample+1,65536,65536);
        const uint8_t *bytes=(const uint8_t *)c->input_rgb2yuv_table;
        printf("matrix layout %d code=%d ",sample,code);
        for(size_t i=0;i<sizeof(c->input_rgb2yuv_table);i++) printf("%02x",bytes[i]);
        putchar('\n');
    }
    sws_freeContext(p);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    empty_context();
    cache_case();
    active_frames();
    const int fmt[][2] = {
        {AV_PIX_FMT_YUV420P,AV_PIX_FMT_RGB24}, {AV_PIX_FMT_RGB24,AV_PIX_FMT_YUV420P},
        {AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P}, {AV_PIX_FMT_GRAY16LE,AV_PIX_FMT_GRAY8},
        {AV_PIX_FMT_YUVA420P10LE,AV_PIX_FMT_YUVA444P10LE}, {AV_PIX_FMT_RGB0,AV_PIX_FMT_RGB24},
        {AV_PIX_FMT_XYZ12LE,AV_PIX_FMT_RGB48LE}, {AV_PIX_FMT_YUVJ420P,AV_PIX_FMT_RGBA}
    };
    for (int i=0;i<8;i++) for(int init=0;init<2;init++) {
        matrix_case(fmt[i][0],fmt[i][1],1,init);
        if(init) matrix_case(fmt[i][0],fmt[i][1],2,1);
    }
    validation();
    partial();
    threaded_failure();
    rgb_coefficients();
    return 0;
}
