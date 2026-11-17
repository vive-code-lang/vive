/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/hwconfig.h"
#include "libavcodec/internal.h"
#include "libavcodec/decode.h"
#include "libavutil/avassert.h"
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"

static void text(const char *str){printf("%s",str?str:"-");}
static unsigned warnings;
static void log_cb(void *opaque,int level,const char *format,va_list args){if(strstr(format,"not in the full list"))warnings++;}
static void registry(void)
{
    const AVCodecDescriptor *d=NULL;unsigned descriptors=0,profiles=0;
    while((d=avcodec_descriptor_next(d))){
        printf("codec %u ",d->id);text(avcodec_get_name(d->id));
        if(d->profiles)for(const AVProfile *p=d->profiles;p->profile!=AV_PROFILE_UNKNOWN;p++){
            putchar(' ');text(avcodec_profile_name(d->id,p->profile));profiles++;
        }
        putchar('\n');descriptors++;
    }
    const AVCodec *c;void *it=NULL;int codecs=0;
    while((c=av_codec_iterate(&it))){
        printf("registered %s %d/%d/%d",c->name,av_codec_is_encoder(c),av_codec_is_decoder(c),avpriv_codec_get_cap_skip_frame_fill_param(c));
        if(c->profiles)for(const AVProfile *p=c->profiles;p->profile!=AV_PROFILE_UNKNOWN;p++){putchar(' ');text(av_get_profile_name(c,p->profile));}
        for(int i=-1;i<4;i++){
            const AVCodecHWConfig *hw=avcodec_get_hw_config(c,i);
            if(hw)printf(" hw%d=%d/%d",i,hw->pix_fmt,hw->methods);
        }
        putchar('\n');codecs++;
    }
    static const AVProfile synthetic[]={{7,"first"},{7,"duplicate"},{-3,"negative"},{4,NULL},{AV_PROFILE_UNKNOWN,NULL}};
    static const AVCodecHWConfigInternal hw0={.public={.pix_fmt=AV_PIX_FMT_NV12,.methods=7}},hw1={.public={.pix_fmt=AV_PIX_FMT_P010LE,.methods=3}};
    static const AVCodecHWConfigInternal *const hws[]={&hw0,&hw1,NULL};
    FFCodec f={.p={.name="probe",.profiles=synthetic},.is_decoder=1,.hw_configs=hws,.caps_internal=FF_CODEC_CAP_SKIP_FRAME_FILL_PARAM};
    int lookups[]={7,-3,4,0,AV_PROFILE_UNKNOWN};
    for(size_t i=0;i<sizeof(lookups)/sizeof(*lookups);i++){text(av_get_profile_name(&f.p,lookups[i]));putchar('/');}
    for(int i=-1;i<5;i++){
        const AVCodecHWConfig *hw=avcodec_get_hw_config(&f.p,i);printf("%d/",hw?hw->methods:-1);
    }
    printf(" caps=%d null=%d/%d none=",avpriv_codec_get_cap_skip_frame_fill_param(&f.p),av_codec_is_decoder(NULL),av_codec_is_encoder(NULL));
    text(avcodec_get_name(AV_CODEC_ID_NONE));putchar('/');text(avcodec_get_name((enum AVCodecID)INT_MAX));putchar('/');
    text(avcodec_profile_name((enum AVCodecID)INT_MAX,7));putchar('/');text(av_get_profile_name(NULL,AV_PROFILE_UNKNOWN));putchar('\n');
    printf("descriptors=%u profiles=%u registered=%d warnings=%u\n",descriptors,profiles,codecs,warnings);
}
static void byte_ops(void)
{
    uint8_t *data=NULL;unsigned capacity=0;
    const size_t lengths[]={0,23,11,7,47,513,64,5733,0};
    for(unsigned i=0;i<sizeof(lengths)/sizeof(*lengths);i++){
        size_t n=lengths[i];if(data)memset(data,0x5a,capacity);
        if(i%2)av_fast_padded_mallocz(&data,&capacity,n);else av_fast_padded_malloc(&data,&capacity,n);
        av_assert0(data);printf("padded %zu/%u ",n,capacity);fwrite(data,1,n+AV_INPUT_BUFFER_PADDING_SIZE,stdout);putchar('\n');
    }
    av_fast_padded_malloc(&data,&capacity,SIZE_MAX);printf("overflow %d/%u\n",!data,capacity);
    av_fast_padded_mallocz(&data,&capacity,7);av_max_alloc(1);
    av_fast_padded_mallocz(&data,&capacity,8192);av_max_alloc(SIZE_MAX);
    printf("refusal %d/%u\n",!data,capacity);av_freep(&data);
    const unsigned sizes[]={0,1,254,255,256,509,510,511,65535,1048595};
    for(size_t i=0;i<sizeof(sizes)/sizeof(*sizes);i++){
        size_t n=sizes[i]/255+1;uint8_t *buf=av_malloc(n+2);memset(buf,99,n+2);
        unsigned len=av_xiphlacing(buf+1,sizes[i]);printf("lace %u %u ",sizes[i],len);
        fwrite(buf,1,n+2,stdout);putchar('\n');av_free(buf);
    }
    static const uint16_t pairs[][2]={{0,0},{1,2},{65535,0},{1,2},{512,65535},{0xffff,7}};
    for(int size=-1;size<=6;size++)for(int i=0;i<6;i++){
        int row[]={ff_match_2uint16(pairs,size,pairs[i][0],pairs[i][1]),ff_match_2uint16(pairs,size,65536,-1)};
        fwrite(row,sizeof(*row),2,stdout);
    }
}
static void properties(void)
{
    size_t size=691;AVCPBProperties *cpb=av_cpb_properties_alloc(&size);av_assert0(cpb);
    printf("cpb %zu %"PRIu64" ",size,cpb->vbv_delay);fwrite(cpb,1,size,stdout);av_free(cpb);
    size=781;av_max_alloc(1);cpb=av_cpb_properties_alloc(&size);av_max_alloc(SIZE_MAX);
    printf(" refusal=%d/%zu\n",!cpb,size);av_free(cpb);
    AVFrame *f=av_frame_alloc();
    int encodings[]={AV_MATRIX_ENCODING_DOLBY,AV_MATRIX_ENCODING_DPLII,AV_MATRIX_ENCODING_NONE,226};
    for(size_t i=0;i<sizeof(encodings)/sizeof(*encodings);i++){
        int rc=ff_side_data_update_matrix_encoding(f,encodings[i]);
        AVFrameSideData *sd=av_frame_get_side_data(f,AV_FRAME_DATA_MATRIXENCODING);
        printf("matrix=%d/%d/%zu ",rc,f->nb_side_data,sd->size);fwrite(sd->data,1,sd->size,stdout);putchar('\n');
    }
    av_frame_unref(f);av_max_alloc(1);int rc=ff_side_data_update_matrix_encoding(f,AV_MATRIX_ENCODING_DOLBY);av_max_alloc(SIZE_MAX);
    printf("matrix-refusal %d/%d\n",rc,f->nb_side_data);av_frame_free(&f);
}
static uint32_t bcd(unsigned n){return (n/10)*16+n%10;}
static void timecodes(void)
{
    AVFrame *f=av_frame_alloc();
    for(int absent=0;absent<2;absent++){
        void *data=(void*)(uintptr_t)7;size_t n=723;
        int rc=ff_alloc_timecode_sei(absent?f:NULL,(AVRational){25,1},0,&data,&n);
        printf("absent %d/%d/%zu\n",rc,!data,n);
    }
    static const AVRational rates[]={{24,1},{25,1},{30000,1001},{50,1},{60000,1001}};
    static const size_t prefixes[]={0,1,5,17,64};
    for(unsigned m=0;m<=3;m++){
        av_frame_unref(f);AVFrameSideData *side=av_frame_new_side_data(f,AV_FRAME_DATA_S12M_TIMECODE,(m+1)*4);
        uint32_t clocks[4]={(m|0x80),0,0,0};
        for(int q=0;q<4;q++){
            for(unsigned j=1;j<=m;j++)clocks[j]=(bcd((j*5+q*3)%24))|(bcd((j*7+19*q)%60)<<8)|
              (bcd((j*13+5*q)%60)<<16)|(bcd((j*3+q*5)%25)<<24)|((uint32_t)(q&1)<<30);
            memcpy(side->data,clocks,side->size);
            for(size_t r=0;r<sizeof(rates)/sizeof(*rates);r++)for(size_t p=0;p<sizeof(prefixes)/sizeof(*prefixes);p++){
                void *data=NULL;size_t n=581;int rc=ff_alloc_timecode_sei(f,rates[r],prefixes[p],&data,&n);
                av_assert0(!rc && data);printf("clock %u/%d/%zu/%zu/%zu ",m,q,r,p,n);
                fwrite(data,1,prefixes[p]+n,stdout);putchar('\n');av_free(data);
            }
        }
    }
    void *data=(void*)(uintptr_t)7;size_t n=345;av_max_alloc(1);
    int rc=ff_alloc_timecode_sei(f,rates[0],2,&data,&n);av_max_alloc(SIZE_MAX);
    printf("time-refusal %d/%d/%zu\n",rc,!data,n);av_frame_free(&f);
}
static int damaged(const char *which)
{
    AVFrame *f=av_frame_alloc();int rc;
    if (!strcmp(which,"short-matrix")) {
        AVFrameSideData *sd=av_frame_new_side_data(f,AV_FRAME_DATA_MATRIXENCODING,1);
        *sd->data=121;rc=ff_side_data_update_matrix_encoding(f,AV_MATRIX_ENCODING_DOLBY);
        printf("matrix %d preserved=%d\n",rc,*sd->data==121);
        av_frame_free(&f);return rc!=AVERROR_INVALIDDATA;
    }
    int overflow=!strcmp(which,"prefix-overflow");
    if(!overflow && strcmp(which,"short-clocks"))return 2;
    AVFrameSideData *sd=av_frame_new_side_data(f,AV_FRAME_DATA_S12M_TIMECODE,4);
    uint32_t m=overflow?0:3;memcpy(sd->data,&m,4);void *out=(void*)(uintptr_t)1;size_t n=732;
    rc=ff_alloc_timecode_sei(f,(AVRational){25,1},overflow?SIZE_MAX-1:0,&out,&n);
    printf("clock %d empty=%d size=%zu\n",rc,!out,n);
    if(out && out!=(void*)(uintptr_t)1)av_free(out);
    av_frame_free(&f);return rc!=(overflow?AVERROR(ENOMEM):AVERROR_INVALIDDATA);
}
#ifdef VIVE_CODEC_LOOKUP_FIXTURE
static const AVCodecDescriptor desc={.name="descriptor"};
static const AVCodec decoder={.name="decoder"},encoder={.name="encoder"};
static int desc_calls,dec_calls,enc_calls;
const AVCodecDescriptor *cu_fixture_descriptor(enum AVCodecID id)
{ desc_calls++;return id==AV_CODEC_ID_H264?&desc:NULL; }
const AVCodec *cu_fixture_decoder(enum AVCodecID id)
{ dec_calls++;return id==AV_CODEC_ID_MJPEG?&decoder:NULL; }
const AVCodec *cu_fixture_encoder(enum AVCodecID id)
{ enc_calls++;return id==AV_CODEC_ID_MJPEG||id==AV_CODEC_ID_FLAC?&encoder:NULL; }
static int fallback_names(void)
{
    const enum AVCodecID ids[]={AV_CODEC_ID_NONE,AV_CODEC_ID_H264,AV_CODEC_ID_MJPEG,AV_CODEC_ID_FLAC,AV_CODEC_ID_PCM_S16LE};
    for(size_t i=0;i<sizeof(ids)/sizeof(*ids);i++)printf("%s ",avcodec_get_name(ids[i]));
    printf("calls=%d/%d/%d warnings=%u\n",desc_calls,dec_calls,enc_calls,warnings);
    return 0;
}
#endif
int main(int argc,char **argv)
{
    av_log_set_callback(log_cb);
#ifdef VIVE_CODEC_LOOKUP_FIXTURE
    if (argc==2 && !strcmp(argv[1],"fallback"))return fallback_names();
#endif
    if(argc==2)return damaged(argv[1]);
    registry();byte_ops();properties();timecodes();return 0;
}
