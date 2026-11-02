/* Count the named original seek+read_packet+unref path after opening the film.
 * The untimed preflight also writes every compressed AVPacket to compare wire. */
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/file.h"
#include "libavutil/mem.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
typedef struct {uint8_t *data;size_t bytes;int64_t pos;} Media;
static int read_media(void *arg,uint8_t *buf,int amount)
{
    Media *m=arg;
    if((uint64_t)m->pos>=m->bytes)return AVERROR_EOF;
    int n=FFMIN((size_t)amount,m->bytes-m->pos);
    memcpy(buf,m->data+m->pos,n);m->pos+=n;return n;
}
static int64_t seek_media(void *arg,int64_t at,int whence)
{
    Media *m=arg;
    if(whence==AVSEEK_SIZE)return m->bytes;
    if(whence==SEEK_CUR)at+=m->pos;
    if(whence==SEEK_END)at+=m->bytes;
    if(at<0)return AVERROR(EINVAL);
    return m->pos=at;
}
int main(int argc,char **argv)
{
    if(argc!=8)return 2;
    int blocks=atoi(argv[4]),cadence=atoi(argv[5]),npackets=atoi(argv[6]);const char *name=argv[2];
    FILE *compare=!strcmp(argv[7],"-")?NULL:fopen(argv[7],"wb");
    Media m={0};AVIOContext *io=NULL;AVFormatContext *s=NULL;
    if(!strcmp(argv[3],"resident")){
        if(av_file_map(argv[1],&m.data,&m.bytes,0,NULL)<0)return 3;
        io=avio_alloc_context(av_malloc(16384),16384,0,&m,read_media,NULL,seek_media);
        s=avformat_alloc_context();s->pb=io;
    }
    if(avformat_open_input(&s,io?NULL:argv[1],av_find_input_format(name),NULL)<0)return 4;
    const FFInputFormat *demux=ffifmt(s->iformat);AVPacket *pkt=av_packet_alloc();
    int64_t bytes=0,samples=0,marker=0;
    CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;
    for(int k=0;k<npackets;k++){
        int64_t timestamp=(int64_t)(k%blocks)*cadence;
        if(demux->read_seek(s,0,timestamp,0)<0)return 5;
        if(demux->read_packet(s,pkt)<0 || pkt->size<1)return 6;
        bytes+=pkt->size;samples+=pkt->duration;
        marker+=(unsigned)pkt->data[0]+pkt->data[pkt->size-1];
        if(compare)fwrite(pkt->data,1,pkt->size,compare);
        av_packet_unref(pkt);
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    printf("packets=%d bytes=%"PRId64" samples=%"PRId64" marker=%"PRId64"\n",npackets,bytes,samples,marker);
    if(compare)fclose(compare);
    av_packet_free(&pkt);avformat_close_input(&s);
    if(io){av_freep(&io->buffer);avio_context_free(&io);av_file_unmap(m.data,m.bytes);}
    return 0;
}
