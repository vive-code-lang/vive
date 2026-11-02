#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"
#include <valgrind/callgrind.h>
int main(int argc, char **argv)
{
    AVFormatContext *s=NULL;
    AVPacket *p=av_packet_alloc(), *held=av_packet_alloc();
    unsigned n[2]={0};
    int64_t bytes[2]={0},last[2]={0};
    uint8_t *saved=NULL;
    if(argc!=2 || !p || !held)return 2;
    CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;
    int ret=avformat_open_input(&s,argv[1],av_find_input_format("vividas"),NULL);
    if(ret>=0)while((ret=av_read_frame(s,p))>=0){
        int j=p->stream_index;
        n[j]++;bytes[j]+=p->size;last[j]=p->pts;
        if(!held->buf){
            if(av_packet_ref(held,p)<0)return 3;
            saved=av_memdup(p->data,p->size);if(!saved)return 4;
        }
        av_packet_unref(p);
    }
    avformat_close_input(&s);
    CALLGRIND_STOP_INSTRUMENTATION;
    printf("%u %"PRId64" %"PRId64" %u %"PRId64" %"PRId64" %d retained=%d changed=%d\n",
           n[0],bytes[0],last[0],n[1],bytes[1],last[1],ret,held->size,memcmp(saved,held->data,held->size)!=0);
    fwrite(held->data,1,held->size,stdout);av_free(saved);av_packet_free(&held);av_packet_free(&p);
    return ret==AVERROR_EOF?0:1;
}
