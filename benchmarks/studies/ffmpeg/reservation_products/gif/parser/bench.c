#define _GNU_SOURCE
#include <libavcodec/avcodec.h>
#include <libavutil/mem.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static uint64_t clock_ns(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc!=4&&argc!=5)return 2;
    int chunk=atoi(argv[2]),passes=atoi(argv[3]);
    FILE *in=fopen(argv[1],"rb");fseek(in,0,SEEK_END);long size=ftell(in);rewind(in);
    int blocks=(size+chunk-1)/chunk;
    uint8_t *slabs=av_calloc(blocks,(size_t)chunk+AV_INPUT_BUFFER_PADDING_SIZE);
    for(int i=0;i<blocks;i++) fread(slabs+i*((size_t)chunk+AV_INPUT_BUFFER_PADDING_SIZE),1,chunk,in);
    fclose(in);
    AVCodecContext *c=avcodec_alloc_context3(NULL);c->codec_type=AVMEDIA_TYPE_VIDEO;c->codec_id=AV_CODEC_ID_GIF;
    uint64_t sum=0,count=0,start=clock_ns();
    for(int pass=0;pass<passes;pass++){
        AVCodecParserContext *p=av_parser_init(AV_CODEC_ID_GIF);
        for(int i=0;i<=blocks;i++){
            uint8_t *data= i<blocks ? slabs+i*((size_t)chunk+AV_INPUT_BUFFER_PADDING_SIZE):NULL;
            int n=i==blocks?0:(size-i*(long)chunk < chunk ? size-i*(long)chunk : chunk);
            int at=0;
            do {
                uint8_t *out;int length;
                int used=av_parser_parse2(p,c,&out,&length,data?data+at:NULL,n-at,AV_NOPTS_VALUE,AV_NOPTS_VALUE,i*(int64_t)chunk+at);
                if (used<0||(!used&&!length&&at<n))return 3;
                if(length&&argc==5){ int64_t metadata[]={length,p->duration,p->key_frame,p->pict_type,p->pts,p->dts,p->pos};fwrite(metadata,sizeof(metadata),1,stdout);fwrite(out,1,length,stdout); }
                if (length){sum+=length*17U+p->duration*5U+p->key_frame+out[0]+out[length-1];count++;}
                at+=used;
            } while(at<n);
        }
        av_parser_close(p);
    }
    uint64_t elapsed=clock_ns()-start;
    if(argc!=5)printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",elapsed,count,sum);
    avcodec_free_context(&c);av_free(slabs);return 0;
}
