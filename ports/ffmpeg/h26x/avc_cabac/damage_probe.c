/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

typedef struct Probe {
    unsigned seed, allocations;
    uint8_t *packed;
    unsigned capacity;
} Probe;

static int allocate_picture(AVCodecContext *c, AVFrame *f, int flags)
{
    Probe *p = c->opaque;
    int ret = avcodec_default_get_buffer2(c, f, flags);
    if (ret < 0)
        return ret;
    /* An error-concealed macroblock can retain destination data. Supply the
     * same initial bytes for each allocation in both decoder executions. */
    for (int i = 0; i < AV_NUM_DATA_POINTERS && f->buf[i]; ++i)
        memset(f->buf[i]->data, p->seed + 17 * p->allocations + 37 * i, f->buf[i]->size);
    ++p->allocations;
    return 0;
}

static void numbers(const int64_t *values, size_t count)
{
    if (fwrite(values, sizeof(*values), count, stdout) != count)
        exit(5);
}

static void packet(AVCodecContext *c, AVFrame *f, AVPacket *pkt)
{
    Probe *p = c->opaque;
    int ret = avcodec_send_packet(c, pkt);
    int64_t sent[] = { 0, ret, pkt ? pkt->size : 0 };
    numbers(sent, 3);
    if (ret < 0)
        return;
    for (;;) {
        ret = avcodec_receive_frame(c, f);
        if (ret < 0) {
            int64_t end[] = { 1, ret, p->allocations };
            numbers(end, 3);
            return;
        }
        int bytes = av_image_get_buffer_size(f->format, f->width, f->height, 1);
        if (bytes < 0)
            exit(5);
        av_fast_malloc(&p->packed, &p->capacity, bytes);
        if (!p->packed || av_image_copy_to_buffer(p->packed, bytes, (const uint8_t *const *)f->data,
                                                  f->linesize, f->format, f->width, f->height, 1) != bytes)
            exit(5);
        int64_t frame[] = { 2, f->width, f->height, f->format, f->pict_type, f->flags, f->pts,
                            f->pkt_dts, f->duration, f->decode_error_flags, bytes };
        numbers(frame, sizeof(frame) / sizeof(*frame));
        if (fwrite(p->packed, 1, bytes, stdout) != bytes)
            exit(5);
        av_frame_unref(f);
    }
}

int main(int argc, char **argv)
{
    if (argc != 2 && argc != 4)
        return 2;
    const int input_file = argc == 4;
    Probe p = { .seed = strtoul(argv[1], NULL, 0) };
    AVFormatContext *fmt = NULL;
    AVCodecContext *c;
    AVPacket *pkt = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    av_log_set_level(AV_LOG_QUIET);
    if (!pkt || !f || !codec || !(c = avcodec_alloc_context3(codec)))
        return 3;
    if (avformat_open_input(&fmt, input_file ? argv[2] : "pipe:0",
                            input_file ? NULL : av_find_input_format("h264"), NULL) < 0)
        return 3;
    if (input_file && avformat_find_stream_info(fmt, NULL) < 0)
        return 3;
    int stream = input_file ? av_find_best_stream(fmt, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0) : 0;
    if (!fmt->nb_streams || stream < 0 ||
        avcodec_parameters_to_context(c, fmt->streams[stream]->codecpar) < 0)
        return 3;
    if (input_file)
        c->err_recognition = !strcmp(argv[3], "explode") ? AV_EF_EXPLODE : AV_EF_IGNORE_ERR;
    c->thread_count = 1;
    c->opaque = &p;
    c->get_buffer2 = allocate_picture;
    if (avcodec_open2(c, codec, NULL) < 0)
        return 3;
    int ret;
    while ((ret = av_read_frame(fmt, pkt)) >= 0) {
        if (pkt->stream_index == stream)
            packet(c, f, pkt);
        av_packet_unref(pkt);
    }
    int64_t eof[] = {3, ret, p.allocations};
    numbers(eof, 3);
    packet(c, f, NULL);
    av_free(p.packed);
    av_frame_free(&f);
    av_packet_free(&pkt);
    avcodec_free_context(&c);
    avformat_close_input(&fmt);
    return 0;
}
