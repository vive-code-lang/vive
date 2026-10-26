/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/intreadwrite.h>

#if VIVE_PROBE
void mpa_probe_begin(void);
void mpa_probe_end(void);
#endif

typedef struct { unsigned created, released; } Owners;
typedef struct { Owners *owners; int payload; } Plane;
enum { GUARD = 32 };

static void release_plane(void *opaque, uint8_t *data) {
    Plane *plane = opaque;
    for (int i = 0; i < GUARD; ++i) assert(data[plane->payload+i] == 0xa5);
    plane->owners->released++;
    av_free(data);
    av_free(plane);
}

static int guarded_buffer(AVCodecContext *ctx, AVFrame *f, int flags) {
    if (getenv("VIVE_MPA_DENY_FRAME")) {
        fputs("HOST DENIED\n",stderr);
        return AVERROR(ENOMEM);
    }
    Owners *owners = ctx->opaque;
    int ch = f->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(f->format) ? ch : 1;
    int total = av_samples_get_buffer_size(NULL,ch,f->nb_samples,f->format,0);
    assert(total > 0 && ch <= 2);
    f->linesize[0] = total/planes;
    for (int p=0; p<planes; ++p) {
        Plane *plane = av_malloc(sizeof(*plane));
        uint8_t *data = av_malloc(f->linesize[0]+GUARD);
        assert(plane && data);
        *plane = (Plane){owners, f->linesize[0]};
        memset(data,0xa5,f->linesize[0]+GUARD);
        f->buf[p] = av_buffer_create(data,f->linesize[0]+GUARD,release_plane,plane,0);
        assert(f->buf[p]);
        f->data[p] = data;
        owners->created++;
    }
    f->extended_data = f->data;
    return 0;
}

static int receive(AVCodecContext *ctx, AVFrame *frame, FILE *pcm, unsigned *frames) {
    int ret;
    while ((ret=avcodec_receive_frame(ctx,frame)) >= 0) {
        int ch=frame->ch_layout.nb_channels, width=av_get_bytes_per_sample(frame->format);
        int planar=av_sample_fmt_is_planar(frame->format), n=frame->nb_samples;
        assert(frame->buf[0] && n > 0 && (width==2 || width==4));
        printf("F %d %d %d %s %" PRId64 " %" PRId64 " %" PRId64 " %td\n",n,ch,frame->sample_rate,
               av_get_sample_fmt_name(frame->format),frame->pts,frame->pkt_dts,frame->duration,
               frame->extended_data[0]-frame->buf[0]->data);
        for (int i=0;i<n;++i) for (int c=0;c<ch;++c) {
            const uint8_t *p=frame->extended_data[planar?c:0]+width*(size_t)(planar?i:i*ch+c);
            uint8_t sample[4];
            if (width==2) AV_WL16(sample,AV_RN16(p));
            else AV_WL32(sample,AV_RN32(p));
            assert(fwrite(sample,1,width,pcm)==(size_t)width);
        }
        ++*frames;
        av_frame_unref(frame);
    }
    return ret==AVERROR(EAGAIN)||ret==AVERROR_EOF ? 0 : ret;
}

static void mutate(AVPacket *pkt, const char *mode) {
    assert(av_packet_make_writable(pkt)==0 && pkt->size>=20);
    if (!strcmp(mode,"crc")) pkt->data[4]^=1;
    else if (!strcmp(mode,"free")) pkt->data[2]&=15;
    else if (!strcmp(mode,"short")) av_shrink_packet(pkt,8);
    else if (!strncmp(mode,"bytes-",6)) av_shrink_packet(pkt,atoi(mode+6));
    else if (!strncmp(mode,"part-",5)) {
        int v=atoi(mode+5), side=4+(!(pkt->data[1]&1))*2;
        assert((pkt->data[1]&0x18)==0x18 && (pkt->data[3]>>6)!=3 && (unsigned)v<4096);
        pkt->data[side+2]=(pkt->data[side+2]&0xf0)|(v>>8);
        pkt->data[side+3]=v;
    }
    else {
        assert(!strcmp(mode,"big") && (pkt->data[1]&0x18)==0x18 && (pkt->data[3]>>6)!=3);
        int side=4+(!(pkt->data[1]&1))*2;
        pkt->data[side+4]=255;
        pkt->data[side+5]|=128;
    }
}

int main(int argc, char **argv) {
    assert(argc==5);
    const AVCodec *codec=avcodec_find_decoder_by_name(argv[1]);
    enum AVSampleFormat fmt=av_get_sample_fmt(argv[2]);
    AVFormatContext *demux=NULL;
    assert(codec && fmt!=AV_SAMPLE_FMT_NONE && avformat_open_input(&demux,argv[3],av_find_input_format("mp3"),NULL)==0);
    assert(avformat_find_stream_info(demux,NULL)>=0);
    int index=av_find_best_stream(demux,AVMEDIA_TYPE_AUDIO,-1,-1,NULL,0);
    assert(index>=0);
    AVStream *st=demux->streams[index];
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    assert(ctx && avcodec_parameters_to_context(ctx,st->codecpar)==0);
    Owners owners={0};
    ctx->request_sample_fmt=fmt;
    ctx->pkt_timebase=st->time_base;
    ctx->thread_count=1;
    ctx->get_buffer2=guarded_buffer;
    ctx->opaque=&owners;
    const char *crc=getenv("VIVE_MPA_CRC");
    if(crc) ctx->err_recognition=AV_EF_CRCCHECK|(!strcmp(crc,"strict")?AV_EF_EXPLODE:0);
    assert(avcodec_open2(ctx,codec,NULL)==0);
    AVPacket *pkt=av_packet_alloc();
    AVFrame *f=av_frame_alloc();
    FILE *pcm=fopen(argv[4],"wb");
    assert(pkt && f && pcm);
    unsigned frames=0,packets=0;
    int ret=0;
    printf("T %d %d\n",st->time_base.num,st->time_base.den);
#if VIVE_PROBE
    mpa_probe_begin();
#endif
    while (ret>=0 && av_read_frame(demux,pkt)>=0) {
        if (pkt->stream_index==index) {
            if (!packets && getenv("VIVE_MPA_MUTATE")) mutate(pkt,getenv("VIVE_MPA_MUTATE"));
            size_t extent;
            const uint8_t *skip=av_packet_get_side_data(pkt,AV_PKT_DATA_SKIP_SAMPLES,&extent);
            assert(!skip||extent>=10);
            printf("P %" PRId64 " %d %" PRId64 " %" PRId64 " %" PRId64 " %u %u\n",pkt->pos,pkt->size,pkt->pts,
                   pkt->dts,pkt->duration,skip?AV_RL32(skip):0,skip?AV_RL32(skip+4):0);
            uint8_t *copy=av_memdup(pkt->data,pkt->size);
            assert(copy);
            ret=avcodec_send_packet(ctx,pkt);
            if(ret>=0) ret=receive(ctx,f,pcm,&frames);
            assert(!memcmp(copy,pkt->data,pkt->size));
            av_free(copy);
            ++packets;
        }
        av_packet_unref(pkt);
        if (getenv("VIVE_MPA_ONE")) break;
    }
    if(ret>=0) {
        ret=avcodec_send_packet(ctx,NULL);
        if(ret>=0) ret=receive(ctx,f,pcm,&frames);
    }
#if VIVE_PROBE
    mpa_probe_end();
#endif
    av_packet_free(&pkt);
    av_frame_free(&f);
    avcodec_free_context(&ctx);
    avformat_close_input(&demux);
    fclose(pcm);
    printf("E %d %u %u %u %u\n",ret,packets,frames,owners.created,owners.released);
    assert(owners.created==owners.released);
    return ret<0?23:0;
}
