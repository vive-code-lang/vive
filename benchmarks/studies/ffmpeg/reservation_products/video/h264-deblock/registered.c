/* Decode a complete registered H.264 input from constrained public AVIO reads. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/adler32.h>
#include <libavutil/cpu.h>
#include <libavutil/imgutils.h>
#include <libavutil/pixdesc.h>

extern void ff_r50_h264_deblock_start_trace(void) __attribute__((weak));
typedef struct Source { const uint8_t *data; size_t size, position, chunk; } Source;
typedef struct Grade { AVFrame *frame; int frames, limit; FILE *out; uint64_t pixels, cpu_ns; } Grade;
static uint64_t ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000+t.tv_nsec; }
static int read_packet(void *opaque, uint8_t *to, int count) {
    Source *s=opaque; size_t n=FFMIN(s->size-s->position,FFMIN((size_t)count,s->chunk));
    if (!n) return AVERROR_EOF;
    memcpy(to,s->data+s->position,n);s->position+=n;return n;
}
static int64_t seek_cb(void *opaque, int64_t offset, int whence) {
    Source *s=opaque; if (whence==AVSEEK_SIZE) return s->size;
    if (whence==SEEK_CUR) offset+=s->position; else if (whence==SEEK_END) offset+=s->size;
    if (offset<0 || offset>(int64_t)s->size) return AVERROR(EINVAL);
    s->position=offset;return offset;
}
static int consume(AVCodecContext *c, AVPacket *pkt, Grade *g) {
    uint64_t t=ns(); int e=avcodec_send_packet(c,pkt);g->cpu_ns+=ns()-t;
    if(e<0) return e;
    while(g->frames<g->limit) {
        t=ns();e=avcodec_receive_frame(c,g->frame);g->cpu_ns+=ns()-t;
        if(e==AVERROR(EAGAIN)||e==AVERROR_EOF)return 0;
        if(e<0)return e;
        AVFrame *f=g->frame;int size=av_image_get_buffer_size(f->format,f->width,f->height,1);
        if(size<0)return size;
        if(g->out) {
            uint8_t *raw=av_malloc(size);if(!raw)return AVERROR(ENOMEM);
            e=av_image_copy_to_buffer(raw,size,(const uint8_t *const*)f->data,f->linesize,f->format,f->width,f->height,1);
            if(e!=size)return AVERROR_INVALIDDATA;
            fprintf(stdout,"%d %d %d %s %d %u %" PRId64 " %d %08" PRIx32 "\n",g->frames,f->width,f->height,av_get_pix_fmt_name(f->format),f->pict_type,f->flags,f->pts,size,av_adler32_update(0,raw,size));
            if (fwrite(raw,1,size,g->out)!=(size_t)size)return AVERROR(EIO);
            av_free(raw);
        }
        ++g->frames;g->pixels+=size;av_frame_unref(f);
    }
    return 0;
}
int main(int argc,char **argv) {
    if(argc!=8) return 2;
    FILE *in=fopen(argv[1],"rb"); if(!in)return 2;
    fseek(in,0,SEEK_END);long size=ftell(in);rewind(in);uint8_t *data=av_malloc(size);if(!data||fread(data,1,size,in)!=(size_t)size)return 2;fclose(in);
    Source input={data,size,0,strtoul(argv[2],0,0)}; if(!strcmp(argv[4],"scalar"))av_force_cpu_flags(0);
    Grade g={av_frame_alloc(),0,atoi(argv[5]),strcmp(argv[6],"-")?fopen(argv[6],"wb"):NULL,0,0};
    AVIOContext *io=avio_alloc_context(av_malloc(32768),32768,0,&input,read_packet,NULL,atoi(argv[3])?seek_cb:NULL);
    AVFormatContext *fmt=avformat_alloc_context();fmt->pb=io;fmt->flags|=AVFMT_FLAG_CUSTOM_IO;
    int e=avformat_open_input(&fmt,NULL,!strcmp(argv[7],"raw")?av_find_input_format("h264"):NULL,NULL);
    if(e<0)return 3;
    if((e=avformat_find_stream_info(fmt,NULL))<0)return 4;
    const AVCodec *codec=NULL;int stream=av_find_best_stream(fmt,AVMEDIA_TYPE_VIDEO,-1,-1,&codec,0);
    if(stream<0||!codec||strcmp(codec->name,"h264"))return 5;
    AVCodecContext *ctx=avcodec_alloc_context3(codec);avcodec_parameters_to_context(ctx,fmt->streams[stream]->codecpar);ctx->thread_count=1;
    if((e=avcodec_open2(ctx,codec,NULL))<0)return 6;
    if(ff_r50_h264_deblock_start_trace)ff_r50_h264_deblock_start_trace();
    AVPacket *pkt=av_packet_alloc();int packets=0;
    while(g.frames<g.limit&&(e=av_read_frame(fmt,pkt))>=0){if(pkt->stream_index==stream){++packets;e=consume(ctx,pkt,&g);}av_packet_unref(pkt);if(e<0)break;}
    if(e==AVERROR_EOF)e=consume(ctx,NULL,&g);
    fprintf(stdout,"H264_DECODE %d %d %d %" PRIu64 " %" PRIu64 "\n",e,packets,g.frames,g.pixels,g.cpu_ns);
    av_packet_free(&pkt);av_frame_free(&g.frame);avcodec_free_context(&ctx);avformat_close_input(&fmt);av_freep(&io->buffer);avio_context_free(&io);av_free(data);
    if(g.out)fclose(g.out);return e<0;
}
