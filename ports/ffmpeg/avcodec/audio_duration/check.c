/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavcodec/codec_par.h"
#include "libavcodec/internal.h"
#include "libavutil/pixdesc.h"

typedef struct Input {
    int rate, channels, align, bits, bytes, frame;
    uint32_t tag;
    int64_t bitrate;
    int extra;
} Input;
static unsigned packets, rates;
static int extremes=1;
static void duration(enum AVCodecID id, Input in)
{
    uint8_t ext[2]={0};
    AVCodecContext c={.codec_id=id,.sample_rate=in.rate,.block_align=in.align,.bits_per_coded_sample=in.bits,
      .frame_size=in.frame,.codec_tag=in.tag,.bit_rate=in.bitrate,.extradata=in.extra?ext:NULL};
    AVCodecParameters p={.codec_id=id,.sample_rate=in.rate,.block_align=in.align,.bits_per_coded_sample=in.bits,
      .frame_size=in.frame,.codec_tag=in.tag,.bit_rate=in.bitrate,.extradata=in.extra?ext:NULL};
    c.ch_layout.nb_channels=p.ch_layout.nb_channels=in.channels;
    int row[]={av_get_audio_frame_duration(&c,in.bytes),av_get_audio_frame_duration2(&p,in.bytes)};
    fwrite(row,sizeof(*row),2,stdout);packets++;
}
static void profile(enum AVCodecID id)
{
    int widths[]={id,av_get_exact_bits_per_sample(id),av_get_bits_per_sample(id)};
    fwrite(widths,sizeof(*widths),3,stdout);
    const int rates[]={-1,0,8000,22050,24000,24001,44100,48000,485100,507150,INT_MAX};
    for(size_t i=0;i<sizeof(rates)/sizeof(*rates);i++)
        duration(id,(Input){rates[i],2,32,4,4096,0,3,192000,1});
    const int align[]={-1,0,1,3,4,12,16,19,20,29,37,38,50,67,128,1024};
    for(size_t i=0;i<sizeof(align)/sizeof(*align);i++)
        duration(id,(Input){48000,2,align[i],4,2001,0,1,192000,1});
    const int bits[]={0,1,2,3,4,5,8,12,16,24,32};
    const int bytes[]={-7,0,1,3,4,8,13,16,19,32,63,127,221,256,1023,2009,4096};
    for(size_t b=0;b<sizeof(bits)/sizeof(*bits);b++)for(size_t j=0;j<sizeof(bytes)/sizeof(*bytes);j++){
        int samples=b%3==0?1024:0;
        duration(id,(Input){44100,(int)(j%4+1),j%3==0?0:17,bits[b],bytes[j],samples,(uint32_t)(j%4),111111,j%2});
    }
    if(!extremes)return;
    duration(id,(Input){INT_MAX,2,64,1,INT_MAX,0,1,INT64_C(5000000000),1});
    duration(id,(Input){465003,3,17,3,INT_MAX/2+37,0,1,89999991,1});
    duration(id,(Input){48000,17,128,3,1000000037,0,9,6700001,0});
    const int channels[]={-1,0,1,2,17,32767,32768,INT_MAX/16,INT_MAX};
    for(size_t c=0;c<sizeof(channels)/sizeof(*channels);c++)for(int big=0;big<3;big++){
        int bytes=(int[]){0,INT_MAX/8+11,INT_MAX}[big];
        duration(id,(Input){INT_MAX,channels[c],big?1:128,4,bytes,0,3,35,1});
        duration(id,(Input){-1,channels[c],big?16:-1,16,bytes,2112,0,0,0});
    }
}
static void bitrate(void)
{
    const AVPixFmtDescriptor *desc=NULL;
    while((desc=av_pix_fmt_desc_next(desc))){
        const AVRational frame[]={{0,0},{25,1},{30000,1001},{1,0},{-7,3},{18,-11}};
        const AVRational base[]={{0,0},{1,25},{1001,30000},{1,0}};
        for(int i=0;i<6;i++)for(int j=0;j<4;j++)for(int k=0;k<3;k++){
            AVCodecContext c={.pix_fmt=av_pix_fmt_desc_get_id(desc),.framerate=frame[i],.time_base=base[j],
                .bits_per_coded_sample=(int[]){0,16,-3}[k],.width=(int[]){640,1931,-17}[k],
                .height=(int[]){480,1087,19}[k]};
            int64_t result=ff_guess_coded_bitrate(&c);fwrite(&result,sizeof(result),1,stdout);rates++;
        }
    }
}
int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"defined"))extremes=0;
    else if(argc==2){
        if(!strcmp(argv[1],"zero-unit")){
            AVCodecParameters p={.codec_id=AV_CODEC_ID_PCM_DVD,.bits_per_coded_sample=INT_MAX,.ch_layout.nb_channels=1};
            int n=av_get_audio_frame_duration2(&p,100);printf("samples=%d\n",n);return !!n;
        }
        if(!strcmp(argv[1],"missing-format")){
            AVCodecContext c={.pix_fmt=AV_PIX_FMT_NONE,.framerate={25,1},.width=32,.height=32};
            int64_t r=ff_guess_coded_bitrate(&c);printf("bitrate=%"PRId64"\n",r);return !!r;
        }
        return 2;
    }
    const AVCodecDescriptor *cd=NULL;int count=0;
    while((cd=avcodec_descriptor_next(cd))){profile(cd->id);count++;}
    profile(AV_CODEC_ID_NONE);profile((enum AVCodecID)INT_MAX);profile((enum AVCodecID)-1);
    for(int fmt=-2;fmt<=AV_SAMPLE_FMT_NB+1;fmt++)for(int be=-2;be<4;be++){
        int id=av_get_pcm_codec(fmt,be);fwrite(&id,sizeof(id),1,stdout);
    }
    bitrate();fprintf(stderr,"codecs=%d packet-cases=%u bitrate-cases=%u\n",count,packets,rates);return 0;
}
