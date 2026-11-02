#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

typedef struct Packet {
    uint8_t *data;
    int size;
    uint32_t tag;
    int64_t pts, dts, pos;
} Packet;

static uint64_t now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW,&ts);
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}
static uint64_t replay(AVCodecParserContext *parser, AVCodecContext *av, const Packet *tape, unsigned count, FILE *out)
{
    uint64_t total=0;
    for (unsigned i=0; i<count; i++) {
        const Packet *p=&tape[i];
        uint8_t *bytes=NULL; int size=0;
        av->codec_tag=p->tag;
        int used=av_parser_parse2(parser,av,&bytes,&size,p->data,p->size,p->pts,p->dts,p->pos);
        total+=(uint64_t)(used+size+parser->key_frame+parser->pict_type+parser->width+parser->height+parser->format+parser->field_order);
        if (out) {
            fprintf(out,"%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",
                    used,size,size?bytes==p->data:bytes==NULL,parser->key_frame,parser->pict_type,parser->width,parser->height,
                    parser->coded_width,parser->coded_height,parser->format,parser->field_order,parser->picture_structure,
                    av->width,av->height,av->pix_fmt,parser->pts,parser->dts,parser->pos,parser->frame_offset,parser->cur_offset,parser->next_frame_offset);
            if (size) fwrite(bytes,1,size,out);
        }
    }
    return total;
}
int main(int argc,char **argv)
{
    if (argc!=5) return 2;
    FILE *in=fopen(argv[2],"rb"); if (!in) return 2;
    Packet *tape=NULL;unsigned count=0;uint8_t header[32];size_t n;
    while ((n=fread(header,1,sizeof(header),in))==sizeof(header)) {
        tape=realloc(tape,(count+1)*sizeof(*tape));
        Packet *p=&tape[count++];p->size=AV_RL32(header);p->tag=AV_RL32(header+4);p->pts=AV_RL64(header+8);p->dts=AV_RL64(header+16);p->pos=AV_RL64(header+24);
        p->data=calloc(1,p->size+AV_INPUT_BUFFER_PADDING_SIZE);
        if (fread(p->data,1,p->size,in)!=(size_t)p->size) return 2;
    }
    fclose(in);if(n) return 2;
    AVCodecParserContext *parser=av_parser_init(AV_CODEC_ID_PRORES);
    AVCodecContext *av=avcodec_alloc_context3(NULL);if(!parser||!av) return 2;
    av->codec_id=AV_CODEC_ID_PRORES;av->codec_type=AVMEDIA_TYPE_VIDEO;
    if (!strcmp(argv[1],"record")) {
        FILE *out=fopen(argv[3],"wb");if(!out)return 2;
        uint64_t sum=replay(parser,av,tape,count,out);fclose(out);
        printf("%u %"PRIu64"\n",count,sum);
    } else {
        int loops=atoi(argv[3]);uint64_t total=0;
        replay(parser,av,tape,count,NULL);uint64_t start=now();
        for(int i=0;i<loops;i++)total+=replay(parser,av,tape,count,NULL);
        printf("%"PRIu64" %"PRIu64" %"PRIu64"\n",(uint64_t)count*loops,total,now()-start);
    }
    av_parser_close(parser);avcodec_free_context(&av);
    for(unsigned i=0;i<count;i++)free(tape[i].data);
    free(tape);return 0;
}
