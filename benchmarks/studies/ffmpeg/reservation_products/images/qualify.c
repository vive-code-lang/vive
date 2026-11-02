/* Emit one complete registered packet or active pixel image from a selected FFCodec. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "selected_codec.h"

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    int encode = !strcmp(argv[1], "encode"), width = atoi(argv[4]), height = atoi(argv[5]);
    enum AVPixelFormat format = av_get_pix_fmt(argv[3]);
    const AVCodec *codec = selected_codec(encode, argv[7]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    FILE *input = fopen(argv[2], "rb");
    if (!input || !ctx || !frame || !packet) return 3;
    ctx->thread_count = 1;
    if (encode) {
        ctx->width = width; ctx->height = height; ctx->pix_fmt = format;
        ctx->time_base = (AVRational){1, 25};
        if (atoi(argv[6]) >= 0) av_opt_set_int(ctx->priv_data, "rle", atoi(argv[6]), 0);
    }
    if (avcodec_open2(ctx, codec, NULL) < 0) return 4;
    if (encode) {
        frame->width=width; frame->height=height; frame->format=format;
        if (av_frame_get_buffer(frame, 32) < 0) return 5;
        int stride=av_image_get_linesize(format, width, 0);
        for (int y=0; y<height; y++)
            if (fread(frame->data[0]+y*frame->linesize[0],1,stride,input) != (size_t)stride) return 6;
        if (format==AV_PIX_FMT_PAL8 && fread(frame->data[1],1,1024,input)!=1024) return 7;
        if (avcodec_send_frame(ctx,frame)<0 || avcodec_receive_packet(ctx,packet)<0) return 8;
        if (fwrite(packet->data,1,packet->size,stdout)!=(size_t)packet->size) return 9;
    } else {
        fseek(input,0,SEEK_END); long n=ftell(input); rewind(input);
        if (av_new_packet(packet,n)<0 || fread(packet->data,1,n,input)!=(size_t)n) return 10;
        if (avcodec_send_packet(ctx,packet)<0 || avcodec_receive_frame(ctx,frame)<0) return 11;
        int size=av_image_get_buffer_size(frame->format,frame->width,frame->height,1);
        uint8_t *raw=av_malloc(size);
        if (!raw || av_image_copy_to_buffer(raw,size,(const uint8_t *const *)frame->data,frame->linesize,
                                            frame->format,frame->width,frame->height,1)!=size) return 12;
        if (fwrite(raw,1,size,stdout)!=(size_t)size) return 13;
        av_free(raw);
    }
    fclose(input); av_frame_free(&frame); av_packet_free(&packet); avcodec_free_context(&ctx);
    return 0;
}
