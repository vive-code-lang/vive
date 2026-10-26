#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"

int main(void)
{
    AVFormatContext *fmt = NULL;
    if (avformat_alloc_output_context2(&fmt, NULL, "yuv4mpegpipe", NULL) < 0)
        return 1;
    AVStream *st = avformat_new_stream(fmt, NULL);
    if (!st || avio_open_dyn_buf(&fmt->pb) < 0)
        return 2;
    st->time_base = (AVRational){ 1, 25 };
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_WRAPPED_AVFRAME;
    st->codecpar->format = AV_PIX_FMT_YUV420P;
    st->codecpar->width = 5;
    st->codecpar->height = 3;
    st->codecpar->chroma_location = AVCHROMA_LOC_LEFT;
    if (avformat_write_header(fmt, NULL) < 0)
        return 3;
    for (int id = 0; id < 3; id++) {
        AVFrame *frame = av_frame_alloc();
        AVPacket *pkt = av_packet_alloc();
        if (!frame || !pkt)
            return 4;
        frame->format = AV_PIX_FMT_YUV420P;
        frame->width = 5;
        frame->height = 3;
        if (av_frame_get_buffer(frame, 32) < 0)
            return 5;
        for (int k = 0; k < 3; k++) {
            int width = k ? 3 : 5, rows = k ? 2 : 3;
            if (frame->linesize[k] <= width)
                return 6;
            if (id == 1 || (id == 2 && k == 1)) {
                frame->data[k] += (rows - 1) * frame->linesize[k];
                frame->linesize[k] = -frame->linesize[k];
            }
            for (int y = 0; y < rows; y++)
                for (int x = 0; x < width; x++)
                    frame->data[k][y * frame->linesize[k] + x] = id*64 + k*16 + y*5 + x;
        }
        pkt->pts = pkt->dts = id;
        pkt->duration = 1;
        pkt->stream_index = st->index;
        pkt->data = (uint8_t *)frame;
        pkt->size = sizeof(*frame);
        if (av_write_frame(fmt, pkt) < 0)
            return 7;
        av_packet_free(&pkt);
        av_frame_free(&frame);
    }
    if (av_write_trailer(fmt) < 0)
        return 8;
    uint8_t *out = NULL;
    int n = avio_close_dyn_buf(fmt->pb, &out);
    fmt->pb = NULL;
    int ok = n > 0 && fwrite(out, 1, n, stdout) == (size_t)n;
    av_free(out);
    avformat_free_context(fmt);
    return ok ? 0 : 9;
}

