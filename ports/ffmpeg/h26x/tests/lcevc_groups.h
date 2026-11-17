/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

/* Match an enhancement access unit to every base packet in decode order;
 * let the caller send each exported or enhanced frame through its own API. */
typedef int (*TestLCEVCPublish)(void *, AVFrame *, int, int, AVRational);

static int by_pts(const void *x, const void *y)
{
    const AVPacket *a = *(AVPacket *const *)x, *b = *(AVPacket *const *)y;
    return (a->pts > b->pts) - (a->pts < b->pts);
}

static int test_lcevc_pixels(AVFrame *frame, int width, int height)
{
    if (frame->width != width || frame->height != height)
        return AVERROR_INVALIDDATA;
    int n = av_image_get_buffer_size(frame->format, width, height, 1);
    uint8_t *data = av_malloc(n);
    if (!data)
        return AVERROR(ENOMEM);
    int ret = av_image_copy_to_buffer(data, n, (const uint8_t *const *)frame->data, frame->linesize,
                                  frame->format, width, height, 1);
    if (ret == n && fwrite(data, 1, n, stdout) != (size_t)n)
        ret = AVERROR(EIO);
    av_free(data);
    return ret < 0 ? ret : 0;
}

static int test_lcevc_drain(AVCodecContext *codec, AVFrame *frame, int width, int height,
                            AVRational time_base, TestLCEVCPublish publish, void *opaque)
{
    int ret;
    while (!(ret = avcodec_receive_frame(codec, frame))) {
        ret = publish(opaque, frame, width, height, time_base);
        av_frame_unref(frame);
        if (ret < 0)
            return ret;
    }
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

static int test_lcevc_group(const char *path, int export, TestLCEVCPublish publish, void *opaque)
{
    AVFormatContext *fmt = NULL;
    av_log_set_level(AV_LOG_ERROR);
    if (avformat_open_input(&fmt, path, NULL, NULL) < 0 || avformat_find_stream_info(fmt, NULL) < 0)
        return 1;
    const AVStreamGroup *group = NULL;
    for (unsigned i = 0; i < fmt->nb_stream_groups; i++)
        if (fmt->stream_groups[i]->type == AV_STREAM_GROUP_PARAMS_LCEVC)
            group = fmt->stream_groups[i];
    if (!group || group->nb_streams != 2)
        return 2;
    unsigned ei = group->params.lcevc->lcevc_index;
    AVStream *base = group->streams[1 - ei], *extra = group->streams[ei];
    if (extra->codecpar->codec_id != AV_CODEC_ID_LCEVC || av_cmp_q(base->time_base, extra->time_base))
        return 3;
    const AVCodec *codec = avcodec_find_decoder(base->codecpar->codec_id);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx || avcodec_parameters_to_context(ctx, base->codecpar) < 0)
        return 4;
    ctx->thread_count = 1;
    if (export)
        ctx->export_side_data |= AV_CODEC_EXPORT_DATA_ENHANCEMENTS;
    ctx->err_recognition = AV_EF_EXPLODE;
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 5;
    AVPacket **packets[2] = {0};
    int count[2] = {0};
    for (;;) {
        AVPacket *p = av_packet_alloc();
        if (av_read_frame(fmt, p) < 0) {
            av_packet_free(&p);
            break;
        }
        if (p->stream_index == base->index || p->stream_index == extra->index) {
            int which = p->stream_index == extra->index;
            if (av_dynarray_add_nofree(&packets[which], &count[which], p) < 0)
                return 6;
        } else {
            av_packet_free(&p);
        }
    }
    qsort(packets[1], count[1], sizeof(*packets[1]), by_pts);
    AVFrame *frame = av_frame_alloc();
    int width = group->params.lcevc->width, height = group->params.lcevc->height;
    for (int i = 0; i < count[0]; i++) {
        AVPacket *p = packets[0][i];
        AVPacket **match = bsearch(&p, packets[1], count[1], sizeof(*packets[1]), by_pts);
        if (!match || p->pts == AV_NOPTS_VALUE)
            return 7;
        uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_LCEVC, (*match)->size);
        if (!side)
            return 8;
        memcpy(side, (*match)->data, (*match)->size);
        if (avcodec_send_packet(ctx, p) < 0 || test_lcevc_drain(ctx, frame, width, height, base->time_base, publish, opaque) < 0)
            return 9;
    }
    if (avcodec_send_packet(ctx, NULL) < 0 || test_lcevc_drain(ctx, frame, width, height, base->time_base, publish, opaque) < 0)
        return 10;
    int finish = publish(opaque, NULL, width, height, base->time_base);
    for (int j = 0; j < 2; j++) {
        for (int i = 0; i < count[j]; i++)
            av_packet_free(&packets[j][i]);
        av_free(packets[j]);
    }
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    avformat_close_input(&fmt);
    return finish < 0 || ferror(stdout);
}
