/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test adapter for pinned libswscale. All pixel conversion is performed by sws_scale_frame. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <libavutil/cpu.h>
#include <libavutil/frame.h>
#include <libavutil/imgutils.h>
#include <libswscale/swscale.h>

struct RangeProbe {
    SwsContext *scale;
    AVFrame *src, *dst;
    int width, height;
};

int range_probe_cpu(int scalar)
{
    av_force_cpu_flags(scalar ? 0 : -1);
    return av_get_cpu_flags();
}

void range_probe_close(struct RangeProbe *p)
{
    if (p) {
        sws_free_context(&p->scale);
        av_frame_free(&p->src);
        av_frame_free(&p->dst);
        free(p);
    }
}

struct RangeProbe *range_probe_open(int w, int h, int align, int start, int bt709)
{
    struct RangeProbe *p = calloc(1, sizeof *p);
    if (!p)
        return NULL;
    p->width = w;
    p->height = h;
    p->scale = sws_alloc_context();
    p->src = av_frame_alloc();
    p->dst = av_frame_alloc();
    int bytes = av_image_get_buffer_size(AV_PIX_FMT_YUV420P, w, h, align);
    if (!p->scale || !p->src || !p->dst || bytes < 0)
        goto fail;
    p->src->width = w;
    p->src->height = h;
    p->src->format = AV_PIX_FMT_YUV420P;
    p->src->color_range = AVCOL_RANGE_JPEG;
    p->src->chroma_location = AVCHROMA_LOC_UNSPECIFIED;
    if (bt709) {
        p->src->colorspace = AVCOL_SPC_BT709;
        p->src->color_primaries = AVCOL_PRI_BT709;
        p->src->color_trc = AVCOL_TRC_BT709;
    }
    p->src->buf[0] = av_buffer_alloc((size_t)bytes + start + 64);
    if (!p->src->buf[0] || av_image_fill_arrays(p->src->data, p->src->linesize,
        p->src->buf[0]->data + start, AV_PIX_FMT_YUV420P, w, h, align) != bytes)
        goto fail;
    return p;
fail:
    range_probe_close(p);
    return NULL;
}

int range_probe_frame(struct RangeProbe *p, const uint8_t *input, uint8_t *output, int pad)
{
    const uint8_t *read = input;
    memset(p->src->buf[0]->data, pad, p->src->buf[0]->size);
    for (int plane = 0; plane < 3; ++plane) {
        int w = plane ? (p->width+1)/2 : p->width;
        int h = plane ? (p->height+1)/2 : p->height;
        for (int y = 0; y < h; ++y) {
            memcpy(p->src->data[plane] + y*p->src->linesize[plane], read, w);
            read += w;
        }
    }
    av_frame_unref(p->dst);
    int rc = av_frame_copy_props(p->dst, p->src);
    if (rc < 0)
        return rc;
    p->dst->width = p->width;
    p->dst->height = p->height;
    p->dst->format = AV_PIX_FMT_YUV420P;
    p->dst->color_range = AVCOL_RANGE_MPEG;
    if ((rc = sws_scale_frame(p->scale, p->dst, p->src)) < 0)
        return rc;
    if (p->dst->format != AV_PIX_FMT_YUV420P || p->dst->width != p->width ||
        p->dst->height != p->height || p->dst->color_range != AVCOL_RANGE_MPEG ||
        p->dst->chroma_location != AVCHROMA_LOC_UNSPECIFIED)
        return -1;
    read = input;
    for (int plane = 0; plane < 3; ++plane) {
        int w = plane ? (p->width+1)/2 : p->width;
        int h = plane ? (p->height+1)/2 : p->height;
        for (int y = 0; y < h; ++y) {
            if (memcmp(p->src->data[plane] + y*p->src->linesize[plane], read, w))
                return -1;
            read += w;
            memcpy(output, p->dst->data[plane] + y*p->dst->linesize[plane], w);
            output += w;
        }
    }
    return 0;
}
