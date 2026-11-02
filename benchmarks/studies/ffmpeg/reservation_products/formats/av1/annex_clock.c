#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/opt.h"
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"

typedef struct { uint8_t *p; int n; } Film;
typedef struct { Film film; int at, chunk; AVFormatContext *format; AVIOContext *io; AVPacket *packet; } Reader;
static int pull(void *opaque, uint8_t *dst, int count) {
    Reader *r=opaque;
    if(r->at==r->film.n)return AVERROR_EOF;
    int n=FFMIN(count,FFMIN(r->chunk,r->film.n-r->at));
    memcpy(dst,r->film.p+r->at,n);r->at+=n;return n;
}
static int64_t ns(clockid_t c) {
    struct timespec t;clock_gettime(c,&t);return (int64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc<4)return 2;
    int rounds=atoi(argv[1]),chunk=atoi(argv[2]),n=argc-3;
    Film *films=calloc(n,sizeof(*films));Reader *readers=calloc(n*rounds,sizeof(*readers));
    const AVInputFormat *format=av_find_input_format("av1"); const FFInputFormat *demux=ffifmt(format);
    av_log_set_level(AV_LOG_QUIET);
    for(int i=0;i<n;i++) {
        FILE *fp=fopen(argv[3+i],"rb");if(!fp)return 3;
        fseek(fp,0,SEEK_END); films[i].n=ftell(fp);rewind(fp);films[i].p=malloc(films[i].n);
        if(fread(films[i].p,1,films[i].n,fp)!=(size_t)films[i].n)return 3;fclose(fp);
    }
    for(int i=0;i<n*rounds;i++) {
        Reader *r=&readers[i];r->film=films[i%n];r->chunk=chunk;
        r->io=avio_alloc_context(av_malloc(32768),32768,0,r,pull,NULL,NULL);r->packet=av_packet_alloc();r->format=avformat_alloc_context();
        AVFormatContext *s=r->format;s->pb=r->io;s->flags|=AVFMT_FLAG_CUSTOM_IO;s->iformat=format;s->priv_data=av_mallocz(demux->priv_data_size);
        *(const AVClass **)s->priv_data=format->priv_class;av_opt_set_defaults(s->priv_data);
        if(demux->read_header(s)<0)return 4;
    }
    uint64_t packets=0,bytes=0;int64_t wall=ns(CLOCK_MONOTONIC),cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
    for(int i=0;i<n*rounds;i++) {
        Reader *r=&readers[i];int ret;
        while((ret=demux->read_packet(r->format,r->packet))>=0) {
#ifdef QUALIFY_PACKET
            AVPacket *p = r->packet;
            int64_t fields[] = {i, p->size, p->stream_index, p->flags, p->pts, p->dts,
                                p->duration, p->pos, p->time_base.num, p->time_base.den};
            fwrite(fields, sizeof(fields), 1, stdout);
            fwrite(p->data, 1, p->size, stdout);
#endif
            bytes+=r->packet->size;packets++;av_packet_unref(r->packet);
        }
        if(ret!=AVERROR_EOF)return 5;
#ifdef QUALIFY_PACKET
        fwrite(&ret, sizeof(ret), 1, stdout);
#endif
    }
    cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=ns(CLOCK_MONOTONIC)-wall;
#ifndef QUALIFY_PACKET
    printf("%"PRId64" %"PRId64" %"PRIu64" %"PRIu64"\n",wall,cpu,packets,bytes);
#endif
    for(int i=0;i<n*rounds;i++) {
        Reader *r=&readers[i];av_packet_free(&r->packet);avformat_close_input(&r->format);av_freep(&r->io->buffer);avio_context_free(&r->io);
    }
    for(int i=0;i<n;i++)free(films[i].p);free(films);free(readers);
    return 0;
}
