/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/avcodec_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

static void bytes(const uint8_t *data, size_t size)
{
    for (size_t i=0; i<size; i++) printf("%02x", data[i]);
}
static void packet(int type, size_t length, uint8_t *data)
{
    AVFrameSideData input = {.type=type, .data=data, .size=length};
    AVPacketSideData *rows=NULL; int count=0;
    for (int pass=0; pass<2; pass++) {
        int rc=av_packet_side_data_from_frame(&rows, &count, &input, (unsigned)pass);
        printf("pkt %d %zu %d %d", type, length, rc, count);
        for (int i=0; i<count; i++) {
            printf(" %d/%zu:", rows[i].type, rows[i].size);
            bytes(rows[i].data, rows[i].size);
            for (size_t k=0;k<AV_INPUT_BUFFER_PADDING_SIZE;k++) av_assert0(rows[i].data[rows[i].size+k]==0);
        }
        input.data++; putchar('\n');
    }
    av_packet_side_data_free(&rows, &count);
}
static void frame(int type, size_t length, uint8_t *data, unsigned flags)
{
    AVPacketSideData input = {.type=type, .data=data, .size=length};
    AVFrameSideData **rows=NULL; int count=0;
    for (int pass=0; pass<2; pass++) {
        int rc=av_packet_side_data_to_frame(&rows,&count,&input,pass ? flags : 0);
        printf("frm %d %zu %u %d %d", type,length,flags,rc,count);
        for (int i=0;i<count;i++){
            printf(" %d/%zu:",rows[i]->type,rows[i]->size);
            bytes(rows[i]->data,rows[i]->size);
        }
        input.data++;putchar('\n');
    }
    av_frame_side_data_free(&rows, &count);
}
static int alias(int to_frame)
{
    static const uint8_t pattern[] = "independent source bytes";
    AVPacketSideData *p=NULL; AVFrameSideData **f=NULL; int n=0,rc,ok;
    if (to_frame) {
        AVFrameSideData *base=av_frame_side_data_new(&f,&n,AV_FRAME_DATA_REPLAYGAIN,sizeof(pattern)+5,0);
        av_assert0(base);memcpy(base->data+5,pattern,sizeof(pattern));
        AVPacketSideData input={.type=AV_PKT_DATA_REPLAYGAIN,.data=base->data+5,.size=sizeof(pattern)};
        rc=av_packet_side_data_to_frame(&f,&n,&input,AV_FRAME_SIDE_DATA_FLAG_REPLACE);
        ok=rc==0 && n==1 && f[0]->size==sizeof(pattern) && !memcmp(f[0]->data,pattern,sizeof(pattern));
        av_frame_side_data_free(&f,&n);
    } else {
        AVPacketSideData *base=av_packet_side_data_new(&p,&n,AV_PKT_DATA_REPLAYGAIN,sizeof(pattern)+5,0);
        av_assert0(base);memcpy(base->data+5,pattern,sizeof(pattern));
        AVFrameSideData input={.type=AV_FRAME_DATA_REPLAYGAIN,.data=base->data+5,.size=sizeof(pattern)};
        rc=av_packet_side_data_from_frame(&p,&n,&input,0);
        ok=rc==0 && n==1 && p[0].size==sizeof(pattern) && !memcmp(p[0].data,pattern,sizeof(pattern));
        av_packet_side_data_free(&p,&n);
    }
    printf("aliased source %d %d\n",to_frame,ok);
    return !ok;
}
static int empty_source(void)
{
    AVFrameSideData input={ .type=AV_FRAME_DATA_REPLAYGAIN,.size=1 };
    AVPacketSideData *dest=NULL; int n=0;
    int rc=av_packet_side_data_from_frame(&dest,&n,&input,0);
    int ok=rc==AVERROR(EINVAL) && n==0;
    av_packet_side_data_free(&dest,&n);
    return !ok;
}
static int refused(void)
{
    uint8_t raw[32]={0};
    AVPacketSideData input={.type=AV_PKT_DATA_REPLAYGAIN,.data=raw,.size=sizeof(raw)};
    AVFrameSideData **rows=NULL;int count=0;
    AVFrameSideData *original=av_frame_side_data_new(&rows,&count,AV_FRAME_DATA_REPLAYGAIN,3,0);
    av_assert0(original);
    original->data[0]=21;
    av_max_alloc(1);
    int rc=av_packet_side_data_to_frame(&rows,&count,&input,AV_FRAME_SIDE_DATA_FLAG_UNIQUE);
    av_max_alloc(SIZE_MAX);
    int ok=rc==AVERROR(ENOMEM) && count==1 && rows[0]==original && original->data[0]==21;
    printf("refused %d %d\n",rc,count);
    av_frame_side_data_free(&rows,&count);
    return !ok;
}
int main(int argc,char **argv)
{
    if(argc>1 && !strcmp(argv[1],"frame-alias")) return alias(1);
    if(argc>1 && !strcmp(argv[1],"packet-alias")) return alias(0);
    if(argc>1 && !strcmp(argv[1],"null-payload")) return empty_source();
    if(argc>1 && !strcmp(argv[1],"refused")) return refused();
    uint8_t data[132]; for(unsigned i=0;i<sizeof(data);i++) data[i]=(i*31u+i/3u)&255;
    const size_t lengths[]={0,1,4,8,17,127};
    for(int i=0;ff_sd_global_map[i].packet<AV_PKT_DATA_NB;i++)
        printf("map %d %d\n",ff_sd_global_map[i].packet,ff_sd_global_map[i].frame);
    for(size_t l=0;l<sizeof(lengths)/sizeof(lengths[0]);l++){
        for(int t=-1;t<AV_FRAME_DATA_EXIF+4;t++) packet(t,lengths[l],data);
        for(int t=-1;t<=AV_PKT_DATA_NB+2;t++)
            for(unsigned f=0;f<8;f++) frame(t,lengths[l],data,f);
    }
    return 0;
}
