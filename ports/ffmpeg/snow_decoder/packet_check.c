/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise codec packet admission and recovery independently of container checks. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/motion_vector.h"

static int frames, errors, vectors, keyframes;
static void value(int64_t v) { fwrite(&v, sizeof(v), 1, stdout); }

static int capture(AVFrame *f)
{
    int n = av_image_get_buffer_size(f->format, f->width, f->height, 1);
    if (n < 0) return n;
    uint8_t *storage = av_malloc(n);
    if (!storage) return AVERROR(ENOMEM);
    int result = av_image_copy_to_buffer(storage, n, (const uint8_t *const *)f->data, f->linesize,
                                         f->format, f->width, f->height, 1);
    if (result >= 0) {
        value(f->width); value(f->height); value(f->format); value(f->pict_type);
        value(f->flags); value(f->pts); value(f->decode_error_flags);
        value(n); fwrite(storage, 1, n, stdout);
    }
    av_free(storage);
    if (result < 0) return result;
    const AVFrameSideData *sd = av_frame_get_side_data(f, AV_FRAME_DATA_MOTION_VECTORS);
    int count = sd ? sd->size / sizeof(AVMotionVector) : 0;
    value(count);
    for (int i = 0; i < count; i++) {
        const AVMotionVector *m = (const AVMotionVector *)sd->data + i;
        value(m->source); value(m->w); value(m->h); value(m->src_x); value(m->src_y);
        value(m->dst_x); value(m->dst_y); value(m->flags);
        value(m->motion_x); value(m->motion_y); value(m->motion_scale);
    }
    frames++; vectors += count; keyframes += f->pict_type == AV_PICTURE_TYPE_I;
    return 0;
}
static int decode(AVCodecContext *c, AVPacket *p, AVFrame *frame)
{
    int result = avcodec_send_packet(c, p);
    value('S'); value(result); value(c->pix_fmt);
    if (result < 0) { errors++; return 0; }
    for (;;) {
        result = avcodec_receive_frame(c, frame);
        value('R'); value(result);
        if (result == AVERROR(EAGAIN) || result == AVERROR_EOF) return 0;
        if (result < 0) { errors++; return 0; }
        result = capture(frame);
        av_frame_unref(frame);
        if (result < 0) return result;
    }
}
static int damage(AVPacket *pkt, int scenario, int index)
{
    if (scenario == 0 || scenario == 6 || index != (scenario <= 2 ? 0 : 2)) return 0;
    int r = av_packet_make_writable(pkt);
    if (r < 0) return r;
    switch (scenario) {
    case 1: av_shrink_packet(pkt, FFMIN(1, pkt->size)); break;
    case 2: memset(pkt->data, 0xff, FFMIN(6, pkt->size)); break;
    case 3: av_shrink_packet(pkt, FFMAX(1, pkt->size / 5)); break;
    case 4: pkt->data[pkt->size / 2] ^= 0x73; break;
    case 5: memset(pkt->data, 0, FFMIN(9, pkt->size)); break;
    }
    return 0;
}
int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    const int scenario = atoi(argv[2]), debug = atoi(argv[3]), export_mvs = atoi(argv[4]);
    if (atoi(argv[5])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    AVFormatContext *fmt = NULL;
    if (avformat_open_input(&fmt, argv[1], NULL, NULL) < 0 ||
        avformat_find_stream_info(fmt, NULL) < 0) return 2;
    const AVCodec *codec = NULL;
    int stream = av_find_best_stream(fmt, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    if (stream < 0 || codec->id != AV_CODEC_ID_SNOW) return 2;
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(); AVPacket *pkt = av_packet_alloc();
    if (!c || !frame || !pkt || avcodec_parameters_to_context(c,fmt->streams[stream]->codecpar) < 0) return 2;
    c->thread_count = 1; c->debug = debug;
    if (export_mvs) c->export_side_data |= AV_CODEC_EXPORT_DATA_MVS;
    if (avcodec_open2(c, codec, NULL) < 0) return 2;
    int index = 0, error = 0;
    while (av_read_frame(fmt, pkt) >= 0) {
        if (pkt->stream_index == stream) {
            if (!(scenario == 6 && !index)) {
                value(index);
                if (damage(pkt, scenario, index) < 0 || decode(c, pkt, frame) < 0) error = 1;
            }
            index++;
        }
        av_packet_unref(pkt);
        if (error) break;
    }
    if (!error && decode(c, NULL, frame) < 0) error = 1;
    fprintf(stderr, "%d %d %d %d\n", frames, errors, vectors, keyframes);
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&c); avformat_close_input(&fmt);
    return error || ferror(stdout);
}
