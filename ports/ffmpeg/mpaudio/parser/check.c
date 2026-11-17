/* Public parser state, emitted bytes, and borrowing across input chunks. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/log.h"

static unsigned missing;
static void capture(void *ctx, int level, const char *fmt, va_list ap)
{
    char message[1024];
    vsnprintf(message, sizeof(message), fmt, ap);
    if (strstr(message, "MP3ADU full parser")) missing++;
}

static int step(AVCodecParserContext *p, AVCodecContext *c, const uint8_t *src, int size,
                int input, int scenario, int start, int serial, int *published)
{
    uint8_t *output = NULL;
    int n = -1;
    int consumed = av_parser_parse2(p,c,&output,&n,src,size,913+start*2,901-start,start+17);
    uintptr_t addr=(uintptr_t)output, base=(uintptr_t)src;
    int64_t alias=!output ? -2 : (size && addr>=base && addr<base+size ? (int64_t)(addr-base) : -1);
    const int64_t row[] = {input,scenario,serial,start,size,consumed,n,alias,c->codec_id,c->sample_rate,
        c->ch_layout.nb_channels,c->ch_layout.order,c->bit_rate,p->duration,p->frame_offset,
        p->next_frame_offset,p->cur_offset,p->pts,p->dts,p->pos,missing,p->key_frame};
    *published = n;
    if (fwrite(row,sizeof(row),1,stdout)!=1 || (n && fwrite(output,1,n,stdout)!=(size_t)n)) exit(2);
    return consumed;
}

static void trace(const uint8_t *bytes, int size, int input, int scenario)
{
    const enum AVCodecID ids[] = {AV_CODEC_ID_MP1,AV_CODEC_ID_MP2,AV_CODEC_ID_MP3,AV_CODEC_ID_MP3ADU};
    const int chunks[] = {1,2,3,4,5,17,31,257};
#ifdef VIVE_AHX_PARSER
    enum AVCodecID id=AV_CODEC_ID_AHX;
#else
    enum AVCodecID id=ids[scenario%4];
#endif
    AVCodecParserContext *p=av_parser_init(id);
    AVCodecContext *c=avcodec_alloc_context3(NULL);
    if (!p || !c) exit(2);
    c->codec_type=AVMEDIA_TYPE_AUDIO; c->codec_id=id;
    c->bit_rate=scenario%3==0 ? 96234 : 0;
    av_channel_layout_default(&c->ch_layout,6);
    if ((scenario/4)&1) p->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    int serial=0,pos=0,chunk=0, published;
    missing=0;
    while (pos<size) {
        int n=scenario<8 ? size-pos : chunks[chunk++ % 8];
        if (n>size-pos) n=size-pos;
        uint8_t *piece=calloc(n+AV_INPUT_BUFFER_PADDING_SIZE,1);
        if (!piece) exit(2);
        memcpy(piece,bytes+pos,n);
        int offset=0;
        while (offset<n) {
            if (serial==7 && scenario==10) c->bit_rate=INT64_C(2500000000);
            int used=step(p,c,piece+offset,n-offset,input,scenario,pos+offset,serial++, &published);
            if (used < 0 || used > n-offset || (!used && !published)) exit(3);
            offset+=used;
        }
        free(piece);
        pos+=n;
    }
    for (int i=0;i<2;i++)
        if (step(p,c,NULL,0,input,scenario,pos,serial++, &published)!=0) exit(3);
    av_parser_close(p);
    avcodec_free_context(&c);
}

int main(int argc, char **argv)
{
    av_log_set_callback(capture);
    for (int i=1;i<argc;i++) {
        FILE *file=fopen(argv[i],"rb");
        if (!file || fseek(file,0,SEEK_END)) return 2;
        long size=ftell(file);
        if (size<0 || fseek(file,0,SEEK_SET)) return 2;
        uint8_t *data=malloc(size+AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data,1,size,file)!=(size_t)size || fclose(file)) return 2;
        for (int scenario=0;scenario<16;scenario++) trace(data,size,i,scenario);
        free(data);
    }
    return fflush(stdout)!=0;
}
