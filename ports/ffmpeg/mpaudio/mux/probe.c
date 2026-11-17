/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/replaygain.h"

static AVStream *new_stream(AVFormatContext *s, int audio, enum AVCodecID id, int rate, int channels)
{
    AVStream *st=avformat_new_stream(s,NULL);
    assert(st);
    st->codecpar->codec_id=id;
    st->codecpar->codec_type=audio ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
    st->time_base=(AVRational){1,48000};
    if (audio) {
        st->codecpar->sample_rate=rate;
        st->codecpar->bit_rate=128000;
        av_channel_layout_default(&st->codecpar->ch_layout,channels);
    } else {
        st->codecpar->width=st->codecpar->height=1;
        st->disposition=AV_DISPOSITION_ATTACHED_PIC;
        av_dict_set(&st->metadata,"title","Cover",0);
        av_dict_set(&st->metadata,"comment","Cover (front)",0);
    }
    return st;
}

static int packet(AVFormatContext *s,int stream,int index,const uint8_t *data,int size,int skip)
{
    AVPacket *p=av_packet_alloc(); assert(p && av_new_packet(p,size)==0);
    memcpy(p->data,data,size);p->stream_index=stream;p->pts=p->dts=index*1152;p->duration=1152;
    if(skip) {
        uint8_t *side=av_packet_new_side_data(p,AV_PKT_DATA_SKIP_SAMPLES,10);assert(side);
        AV_WL32(side,skip==1?1:8000);AV_WL32(side+4,skip==1?10:12500);side[8]=side[9]=0;
    }
    int ret=av_write_frame(s,p);av_packet_free(&p);return ret;
}

int main(int argc,char **argv)
{
    assert(argc==8);
    const char *mode=argv[1];
    int pictures=atoi(argv[2]),version=atoi(argv[3]),frames=atoi(argv[4]),seek=atoi(argv[5]);
    AVFormatContext *s=NULL;FILE *input=fopen(argv[6],"rb"),*out=fopen(argv[7],"wb");
    assert(input && out && avformat_alloc_output_context2(&s,NULL,"mp3",NULL)==0);
    s->flags|=AVFMT_FLAG_BITEXACT;av_log_set_level(AV_LOG_WARNING);
    assert(avio_open_dyn_buf(&s->pb)==0);if(!seek)s->pb->seekable=0;
    if(!strcmp(mode,"picture-first"))new_stream(s,0,AV_CODEC_ID_PNG,0,0);
    int audio=s->nb_streams;
    if(strcmp(mode,"no-audio")) {
        AVStream *st=new_stream(s,1,!strcmp(mode,"wrong-codec")?AV_CODEC_ID_MP2:AV_CODEC_ID_MP3,
                               !strcmp(mode,"unsupported-rate")?50000:44100,
                               !strcmp(mode,"unsupported-layout")?3:2);
        av_dict_set(&st->metadata,"encoder","Lavc libmp3lame",0);
        AVPacketSideData *sd=av_packet_side_data_new(&st->codecpar->coded_side_data,&st->codecpar->nb_coded_side_data,
                                                      AV_PKT_DATA_REPLAYGAIN,sizeof(AVReplayGain),0);
        assert(sd);*(AVReplayGain *)sd->data=(AVReplayGain){.track_gain=-12345678,.track_peak=98233,.album_gain=7654321};
    }
    if(!strcmp(mode,"two-audio"))new_stream(s,1,AV_CODEC_ID_MP3,44100,2);
    if(!strcmp(mode,"data-stream"))new_stream(s,0,AV_CODEC_ID_BIN_DATA,0,0)->codecpar->codec_type=AVMEDIA_TYPE_DATA;
    for(int i=!strcmp(mode,"picture-first");i<pictures;i++)new_stream(s,0,AV_CODEC_ID_PNG,0,0);
    assert(av_opt_set_int(s->priv_data,"id3v2_version",version,0)==0);
    assert(av_opt_set_int(s->priv_data,"write_id3v1",1,0)==0);
    av_dict_set(&s->metadata,"title","some title",0);av_dict_set(&s->metadata,"date","2001",0);
    av_dict_set(&s->metadata,"track","-3/12",0);av_dict_set(&s->metadata,"genre","jAzZ",0);
    av_dict_set(&s->metadata,"comment","a comment long enough to reach track and genre",0);
    int ret=avformat_write_header(s,NULL);printf("header %d\n",ret);
    if(ret>=0) {
        uint8_t bytes[2048],head[4],art[]={0x89,0x50,0x4e,0x47,13,10,26,10,0,0,0,0};
        for(int i=0;i<frames;i++) {
            if(fread(head,1,4,input)!=4){rewind(input);assert(fread(head,1,4,input)==4);}
            unsigned n=AV_RL32(head);assert(n<sizeof(bytes) && fread(bytes,1,n,input)==n);
            if(!strcmp(mode,"damaged") && i%5==3)bytes[0]=0;
            ret=packet(s,audio,i,bytes,n,i==1?1:i+1==frames?2:0);
            if(ret<0)printf("audio %d\n",ret);
            if(i==1 && strcmp(mode,"missing"))for(unsigned j=0;j<s->nb_streams;j++)if((int)j!=audio)
                printf("picture %d\n",packet(s,j,i,art,sizeof(art),0));
            if(i==3 && !strcmp(mode,"duplicate"))printf("duplicate %d\n",packet(s,audio+1,i,art,sizeof(art),0));
        }
        printf("trailer %d\n",av_write_trailer(s));
    }
    uint8_t *result;int n=avio_close_dyn_buf(s->pb,&result);
    assert(n>=0 && fwrite(result,1,n,out)==(size_t)n);av_free(result);s->pb=NULL;
    avformat_free_context(s);fclose(input);fclose(out);return 0;
}
