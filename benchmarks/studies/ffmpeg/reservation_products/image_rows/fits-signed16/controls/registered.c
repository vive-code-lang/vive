/* Drive the same public FFmpeg registration used by applications. */
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include "libavutil/opt.h"

static void ck(int v) {
    if (v < 0) {
        char s[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(v,s,sizeof(s));
        fprintf(stderr,"%d %s\n",v,s);
        exit(3);
    }
}
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static void load_packet(AVPacket *p, const char *file) {
    FILE *f=fopen(file,"rb"); if (!f) exit(2);
    fseek(f,0,SEEK_END);
    long n=ftell(f);
    if (n <= 80 || n > INT32_MAX) exit(2);
    ck(av_new_packet(p,n-80));
    fseek(f,80,SEEK_SET);
    if (fread(p->data,1,n-80,f)!=(size_t)(n-80)) exit(2);
    fclose(f);
}
static void rows(AVFrame *f, FILE *file, int writing) {
    const int planes=av_pix_fmt_count_planes(f->format);
    for (int p=0;p<planes;p++) {
        size_t n=av_image_get_linesize(f->format,f->width,p);
        for (int y=0;y<f->height;y++) {
            uint8_t *row=f->data[p]+(int64_t)y*f->linesize[p];
            if ((writing ? fwrite(row,1,n,file) : fread(row,1,n,file))!=n) exit(2);
        }
    }
}
int main(int argc,char **argv) {
    if (argc!=9) return 2;
    av_log_set_level(AV_LOG_ERROR);
    int enc=!strcmp(argv[1],"encode"), w=atoi(argv[3]),h=atoi(argv[4]),reverse=atoi(argv[6]),repeat=atoi(argv[7]);
    const AVCodec *codec=enc ? avcodec_find_encoder_by_name("fits") : avcodec_find_decoder_by_name("fits");
    if (!codec || codec->id!=AV_CODEC_ID_FITS) return 2;
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->thread_count=1;
    AVPacket *pkt=av_packet_alloc();
    AVFrame *frame=av_frame_alloc();
    if (enc) {
        ctx->width=w; ctx->height=h;ctx->pix_fmt=av_get_pix_fmt(argv[5]);
        ctx->time_base=(AVRational){1,25};
        frame->width=w; frame->height=h; frame->format=ctx->pix_fmt;
        ck(av_frame_get_buffer(frame,64));
        if (reverse) for (int p=0;p<av_pix_fmt_count_planes(frame->format);p++) {
            frame->data[p]+=(int64_t)(h-1)*frame->linesize[p];
            frame->linesize[p]=-frame->linesize[p];
        }
        FILE *f=fopen(argv[2],"rb");if (!f) return 2;
        rows(frame,f,0);fclose(f);
    } else {
        load_packet(pkt,argv[2]);
        ck(av_opt_set_int(ctx->priv_data,"blank_value",60581,0));
    }
    ck(avcodec_open2(ctx,codec,NULL));
    const char *round_mode=getenv("FITS_ROUND");
    if (round_mode) {
        int mode=!strcmp(round_mode,"down")?FE_DOWNWARD:!strcmp(round_mode,"up")?FE_UPWARD:
                 !strcmp(round_mode,"zero")?FE_TOWARDZERO:FE_TONEAREST;
        if (fesetround(mode)) return 4;
    }
    int fp_flags=0;
    uint64_t total=0,first=0;
    FILE *out=strcmp(argv[8],"-")?fopen(argv[8],"wb"):NULL;
    for (int i=0;i<=repeat;i++) {
        if (!i && round_mode) feclearexcept(FE_ALL_EXCEPT);
        if (i==1) first=now();
        if (enc) {
            frame->pts=i;
            ck(avcodec_send_frame(ctx,frame));ck(avcodec_receive_packet(ctx,pkt));
            if (!i && out) fwrite(pkt->data,1,pkt->size,out);
            if (i) total+=pkt->size;
            av_packet_unref(pkt);
        } else {
            pkt->pts=i;
            ck(avcodec_send_packet(ctx,pkt));ck(avcodec_receive_frame(ctx,frame));
            if (!i && out) rows(frame,out,1);
            if (i) total+=av_image_get_buffer_size(frame->format,frame->width,frame->height,1);
            av_frame_unref(frame);
        }
        if (!i && round_mode) fp_flags=fetestexcept(FE_ALL_EXCEPT);
    }
    uint64_t elapsed=now()-first;
    if (out) fclose(out);
    av_frame_free(&frame);av_packet_free(&pkt);avcodec_free_context(&ctx);
    printf("{\"ns\":%"PRIu64",\"calls\":%d,\"bytes\":%"PRIu64",\"fp_flags\":%d}\n",elapsed,repeat,total,fp_flags);
}
