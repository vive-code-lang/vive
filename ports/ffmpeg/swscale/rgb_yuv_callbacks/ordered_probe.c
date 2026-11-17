/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/frame.h"
#include "libswscale/swscale.h"
#include "libswscale/rgb2rgb.h"

static void coefficients(int32_t table[176], int scheme)
{
    static const int32_t compact[9] = {8414,16519,3208,-4857,-9535,14392,14392,-12050,-2342};
    for (unsigned i = 0; i < 176; i++)
        table[i] = (int32_t)(UINT32_C(0x35a78123) * (i + 7));
    for (unsigned i = 0; i < 9; i++)
        table[i] = scheme == 1 ? (int32_t)((UINT32_C(0x638517f3) * (i + 1)) ^ (i << 23)) : compact[i];
    uint8_t *bytes = (uint8_t *)table + 16 * 4 + 16 * 32;
    for (unsigned c = 0; c < 3; c++) {
        for (unsigned i = 0; i < 3; i++) {
            int16_t lane = scheme == 2 ? (int16_t)(0x7fff - 13037 * c - 23831 * i)
                                       : (int16_t)table[c * 3 + 2 - i];
            memcpy(bytes + 16 * c + 2 * i, &lane, sizeof(lane));
        }
    }
}

static void keep(void *ignored, uint8_t *data) {}

static int public_call(int api, uint8_t *memory, size_t size, int w, int h, int ss, int ys, int cs,
                       uint8_t *s, uint8_t *y, uint8_t *u, uint8_t *v)
{
    struct SwsContext *ctx = sws_getContext(w,h,AV_PIX_FMT_BGR24,w,h,AV_PIX_FMT_YUV420P,
                                            SWS_BICUBIC,NULL,NULL,NULL);
    if (!ctx) return -1;
    int result;
    if (api == 1) {
        const uint8_t *input[] = {s,NULL,NULL,NULL};
        uint8_t *output[] = {y,u,v,NULL};
        const int src_stride[] = {ss,0,0,0}, dst_stride[] = {ys,cs,cs,0};
        result = sws_scale(ctx,input,src_stride,0,h,output,dst_stride);
    } else {
        AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
        if (!src || !dst) return -1;
        src->width = dst->width = w; src->height = dst->height = h;
        src->format = AV_PIX_FMT_BGR24; dst->format = AV_PIX_FMT_YUV420P;
        src->data[0] = s; src->linesize[0] = ss;
        dst->data[0] = y; dst->data[1] = u; dst->data[2] = v;
        dst->linesize[0] = ys; dst->linesize[1] = dst->linesize[2] = cs;
        src->buf[0] = av_buffer_create(memory,size,keep,NULL,0);
        dst->buf[0] = av_buffer_create(memory,size,keep,NULL,0);
        if (!src->buf[0] || !dst->buf[0]) return -1;
        result = sws_scale_frame(ctx,dst,src);
        av_frame_free(&src); av_frame_free(&dst);
    }
    sws_freeContext(ctx);
    return result;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    ff_sws_rgb2rgb_init();
    _Alignas(64) uint8_t memory[8192];
    _Alignas(16) int32_t table[176];
    const int offsets[][4] = {{320,2608,4208,5680}, {2048,2048,2056,2063}, {2048,2031,2160,2250},
                              {2048,2304,2401,2400}, {2048,1904,2079,2176}, {2048,2056,2047,2048}};
    int32_t status[] = {0,0};
    const uint64_t size = sizeof(status) + sizeof(memory);
    int api,w,h,layout,signs,matrix,alias,refuse;
    while (scanf("%d%d%d%d%d%d%d%d",&api,&w,&h,&layout,&signs,&matrix,&alias,&refuse) == 8) {
        for (size_t i = 0; i < sizeof(memory); i++) memory[i] = (i * 83 + i * i / 31 + (i >> 2) * 59) & 255;
        int ss = 3 * w + 24, ys = w + 16, cs = w / 2 + 11;
        if (signs & 1) ss = -ss;
        if (signs & 2) ys = -ys;
        if (signs & 4) cs = -cs;
        int chroma_height = (h + 1) / 2;
        const int *base = offsets[layout];
        uint8_t *s = memory + base[0] + (ss < 0 ? (1 - h) * ss : 0);
        uint8_t *y = memory + base[1] + (ys < 0 ? (1 - h) * ys : 0);
        uint8_t *u = memory + base[2] + (cs < 0 ? (1 - chroma_height) * cs : 0);
        uint8_t *v = memory + base[3] + (cs < 0 ? (1 - chroma_height) * cs : 0);
        coefficients(table,matrix);
        int32_t *weights = table;
        if (alias) {
            weights = (int32_t *)(memory + (base[1] & ~15));
            memcpy(weights,table,sizeof(table));
        }
        av_max_alloc(refuse ? 1 : INT32_MAX);
        if (api)
            status[0] = public_call(api,memory,sizeof(memory),w,h,ss,ys,cs,s,y,u,v);
        else {
            ff_rgb24toyv12(s,y,u,v,w,h,ys,cs,ss,weights);
            status[0] = 0;
        }
        if (fwrite(&size,sizeof(size),1,stdout) != 1 || fwrite(status,sizeof(status),1,stdout) != 1 ||
            fwrite(memory,sizeof(memory),1,stdout) != 1 || fflush(stdout)) return 1;
    }
    return ferror(stdin) != 0;
}
