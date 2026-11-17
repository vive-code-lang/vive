/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/stereo3d.h"

static void print_side(const AVFrame *frame, enum AVFrameSideDataType type)
{
    AVFrameSideData *side = av_frame_get_side_data(frame, type);
    if (!side) { printf(" -"); return; }
    printf(" ");
    for (size_t i=0;i<side->size;i++) printf("%02x", side->data[i]);
}
int main(int argc, char **argv)
{
    const AVCodec *decoder=avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    AVCodecContext *ctx=avcodec_alloc_context3(decoder); AVPacket *packet=av_packet_alloc();
    AVFrame *frame=av_frame_alloc();
    ctx->thread_count=1; av_log_set_level(AV_LOG_QUIET);
    if(avcodec_open2(ctx, decoder, NULL)<0) return 1;
    for(int i=1;i<argc;i++) {
        FILE *f=fopen(argv[i],"rb");
        if(!f || fseek(f,0,SEEK_END)) return 1;
        long n=ftell(f);
        if(n<0 || fseek(f,0,SEEK_SET) || av_new_packet(packet,n)<0) return 1;
        if(fread(packet->data,1,n,f)!=(size_t)n) return 1;
        fclose(f);
        int rc=avcodec_send_packet(ctx,packet);
        if(rc>=0) rc=avcodec_receive_frame(ctx,frame);
        printf("%d",rc);
        if(rc>=0) {
            printf(" %d %d %d %d %d/%d",frame->width,frame->height,frame->format,frame->color_range,
                   frame->sample_aspect_ratio.num,frame->sample_aspect_ratio.den);
            print_side(frame,AV_FRAME_DATA_ICC_PROFILE); print_side(frame,AV_FRAME_DATA_DISPLAYMATRIX);
            AVFrameSideData *sd=av_frame_get_side_data(frame,AV_FRAME_DATA_STEREO3D);
            if(sd) {
                const AVStereo3D *stereo=(const AVStereo3D *)sd->data;
                printf(" %d/%d",stereo->type,stereo->flags);
            } else printf(" -");
        }
        puts(""); av_frame_unref(frame); av_packet_unref(packet);
    }
    av_frame_free(&frame); av_packet_free(&packet); avcodec_free_context(&ctx);
    return 0;
}
