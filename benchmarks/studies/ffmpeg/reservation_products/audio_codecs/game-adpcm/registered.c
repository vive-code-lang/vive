#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/channel_layout.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/mem.h>
#include <libavutil/samplefmt.h>

static unsigned fill, fail_at, allocations, frames;
static uint64_t samples, sum;
static int measuring;

static int filled_buffer(AVCodecContext *ctx, AVFrame *f, int flags) {
    ++allocations;
    if (allocations == fail_at) return AVERROR(ENOMEM);
    int ret=avcodec_default_get_buffer2(ctx,f,flags);
    if (ret<0) return ret;
    const char *layout=getenv("VIVE_GAME_PLANES");
    int ch=f->ch_layout.nb_channels;
    if (layout && av_sample_fmt_is_planar(f->format) && ch==14) {
        int stride=(f->nb_samples*2+63)&~63;
        for (int i=0;i<AV_NUM_DATA_POINTERS;++i) av_buffer_unref(&f->buf[i]);
        for (int i=0;i<f->nb_extended_buf;++i) av_buffer_unref(&f->extended_buf[i]);
        av_freep(&f->extended_buf); f->nb_extended_buf=0;
        f->buf[0]=av_buffer_alloc((size_t)stride*ch);
        if (!f->buf[0]) return AVERROR(ENOMEM);
        for (int i=0;i<ch;++i) {
            int pos=stride*((i*3)%ch);
            if (i==13 && !strcmp(layout,"overlap") && allocations==2) pos=stride*6+2;
            f->extended_data[i]=f->buf[0]->data+pos;
            if(i<AV_NUM_DATA_POINTERS)f->data[i]=f->extended_data[i];
        }
    }
    for (int i=0;i<AV_NUM_DATA_POINTERS && f->buf[i];++i)
        memset(f->buf[i]->data,fill,f->buf[i]->size);
    for (int i=0;i<f->nb_extended_buf;++i)
        memset(f->extended_buf[i]->data,fill,f->extended_buf[i]->size);
    return 0;
}

static uint64_t ns(clockid_t kind) {
    struct timespec t; clock_gettime(kind,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static void frame(AVFrame *f, FILE *pcm) {
    int planar=av_sample_fmt_is_planar(f->format);
    int ch=f->ch_layout.nb_channels;
    if (av_get_packed_sample_fmt(f->format)!=AV_SAMPLE_FMT_S16) abort();
    ++frames;
    samples+=(uint64_t)ch*f->nb_samples;
    if (measuring) {
        sum+=((uint16_t *)f->extended_data[0])[0];
        sum+=((uint16_t *)f->extended_data[planar?ch-1:0])[planar?f->nb_samples-1:f->nb_samples*ch-1];
        return;
    }
    printf("F %d %d %d", f->nb_samples,ch,planar);
    for (int p=0;p<(planar?ch:1);++p) {
        AVBufferRef *buf=av_frame_get_plane_buffer(f,p);
        uint8_t *data=f->extended_data[p];
        size_t len=(size_t)f->nb_samples*(planar?1:ch)*2;
        size_t cap=buf->data+buf->size-data;
        if (p+1<ch && planar && f->extended_data[p+1]>data &&
            (uintptr_t)f->extended_data[p+1]-(uintptr_t)data<cap)
            cap=(uintptr_t)f->extended_data[p+1]-(uintptr_t)data;
        int overwritten=0;
        for (size_t i=len;i<cap && i<len+8;++i) overwritten+=data[i]!=fill;
        printf(" %d",overwritten);
    }
    putchar('\n');
    for (int i=0;i<f->nb_samples;++i)
        for (int c=0;c<ch;++c) {
            const int16_t *data=(const int16_t *)f->extended_data[planar?c:0];
            uint8_t pair[2]; AV_WL16(pair,data[planar?i:i*ch+c]);
            if (fwrite(pair,1,2,pcm)!=2) abort();
        }
}

int main(int argc,char **argv) {
    if (argc!=8) return 2;
    const AVCodec *codec=avcodec_find_decoder_by_name(argv[1]);
    if (!codec) return 3;
    int ch=atoi(argv[2]); fill=strtoul(argv[3],NULL,0); fail_at=atoi(argv[4]);
    int repeats=atoi(argv[5]); measuring=!strcmp(argv[7],"-");
    FILE *in=fopen(argv[6],"rb"), *pcm=measuring?NULL:fopen(argv[7],"wb");
    if (!in || (!measuring&&!pcm)) return 4;
    fseek(in,0,SEEK_END);size_t size=(size_t)ftell(in);rewind(in);
    uint8_t *input=malloc(size);if (fread(input,1,size,in)!=size) return 5;fclose(in);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    av_channel_layout_default(&ctx->ch_layout,ch);
    ctx->sample_rate=32000;ctx->bits_per_coded_sample=4;
    ctx->thread_count=1;
    if (!measuring || fail_at) ctx->get_buffer2=filled_buffer;
    int ret=avcodec_open2(ctx,codec,NULL);
    if (!measuring) printf("O %d\n",ret);
    AVFrame *f=av_frame_alloc();AVPacket *pkt=av_packet_alloc();
    uint64_t start=ns(CLOCK_MONOTONIC),cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
    if (ret>=0) for (int rep=0;rep<repeats;++rep) {
        avcodec_flush_buffers(ctx);
        for (size_t at=0;at<size;) {
            if (at+4>size) abort();
            uint32_t n=AV_RL32(input+at);at+=4;
            if (!n) { avcodec_flush_buffers(ctx);if (!measuring) puts("X");continue; }
            if (at+n>size || av_new_packet(pkt,n)<0) abort();
            memcpy(pkt->data,input+at,n);at+=n;
            ret=avcodec_send_packet(ctx,pkt);av_packet_unref(pkt);
            if (!measuring) printf("S %d\n",ret);
            if (ret<0) continue;
            while ((ret=avcodec_receive_frame(ctx,f))>=0) {frame(f,pcm);av_frame_unref(f);}
            if (!measuring) printf("R %d\n",ret);
        }
    }
    cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;uint64_t wall=ns(CLOCK_MONOTONIC)-start;
    if (measuring) printf("%llu %llu %u %llu %llu\n",(unsigned long long)wall,(unsigned long long)cpu,frames,(unsigned long long)samples,(unsigned long long)sum);
    else printf("A %u %u %llu\n",allocations,frames,(unsigned long long)samples);
    av_packet_free(&pkt);av_frame_free(&f);avcodec_free_context(&ctx);free(input);if(pcm)fclose(pcm);return 0;
}
