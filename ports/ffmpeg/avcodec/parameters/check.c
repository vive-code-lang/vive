/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

static void blobs(const uint8_t *extra, int length, const AVPacketSideData *sides, int count)
{
    printf("extra=%d/%d:", !!extra, length);
    for (int i = 0; i < length; i++) printf("%02x", extra[i]);
    if (extra) {
        int zero = 1;
        for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++) zero &= !extra[length+i];
        printf("/pad=%d", zero);
    }
    printf(" sides=%d/%d", !!sides, count);
    for (int i = 0; i < count; i++) {
        printf(" %u/%zu:", sides[i].type, sides[i].size);
        for (size_t j = 0; j < sides[i].size; j++) printf("%02x",sides[i].data[j]);
    }
}
static void layout(const AVChannelLayout *ch)
{
    printf(" channels=%u/%d", ch->order, ch->nb_channels);
    if (ch->order == AV_CHANNEL_ORDER_CUSTOM && ch->u.map) {
        for(int i=0; i<ch->nb_channels; i++)
            printf(" %d/%s", ch->u.map[i].id, ch->u.map[i].name);
    }
}
static void parameters(const AVCodecParameters *p)
{
    printf("par %d/%d/%u bitrate=%"PRId64" bits=%d/%d profile=%d/%d format=%d "
           "video=%dx%d,%d/%d,%d/%d,%d,%d,%d,%d,%d,%d,%d,%d "
           "audio=%d,%d,%d,%d,%d,%d ",
           p->codec_type,p->codec_id,p->codec_tag,p->bit_rate,p->bits_per_coded_sample,
           p->bits_per_raw_sample,p->profile,p->level,p->format,p->width,p->height,
           p->framerate.num,p->framerate.den,p->sample_aspect_ratio.num,p->sample_aspect_ratio.den,
           p->field_order,p->color_range,p->color_primaries,p->color_trc,p->color_space,
           p->chroma_location,p->video_delay,p->alpha_mode,p->sample_rate,p->frame_size,
           p->block_align,p->initial_padding,p->trailing_padding,p->seek_preroll);
    blobs(p->extradata,p->extradata_size,p->coded_side_data,p->nb_coded_side_data);layout(&p->ch_layout);putchar('\n');
}
static void context(const AVCodecContext *p)
{
    printf("ctx %d/%d/%u bitrate=%"PRId64" bits=%d/%d profile=%d/%d format=%d/%d "
           "video=%dx%d,%d/%d,%d/%d,%d,%d,%d,%d,%d,%d,%d,%d "
           "audio=%d,%d,%d,%d,%d,%d delay=%d ",
           p->codec_type,p->codec_id,p->codec_tag,p->bit_rate,p->bits_per_coded_sample,
           p->bits_per_raw_sample,p->profile,p->level,p->pix_fmt,p->sample_fmt,p->width,p->height,
           p->framerate.num,p->framerate.den,p->sample_aspect_ratio.num,p->sample_aspect_ratio.den,
           p->field_order,p->color_range,p->color_primaries,p->color_trc,p->colorspace,
           p->chroma_sample_location,p->has_b_frames,p->alpha_mode,p->sample_rate,p->frame_size,
           p->block_align,p->initial_padding,p->trailing_padding,p->seek_preroll,p->delay);
    blobs(p->extradata,p->extradata_size,p->coded_side_data,p->nb_coded_side_data);layout(&p->ch_layout);putchar('\n');
}
static void fill_blobs(uint8_t **extra, int *len, AVPacketSideData **sides, int *count,
                       AVChannelLayout *ch, int marker, int large)
{
    *len = large ? 111 : 7;
    *extra = av_mallocz(*len + AV_INPUT_BUFFER_PADDING_SIZE);
    memset(*extra,marker,*len);
    *count=3;*sides=av_calloc(3,sizeof(**sides));
    for(int i=0;i<3;i++){
        AVPacketSideData *sd = &(*sides)[i];
        sd->type=i==1?AV_PKT_DATA_NEW_EXTRADATA:AV_PKT_DATA_ICC_PROFILE;
        sd->size=i==1?125:i*3+2;
        sd->data=av_malloc(sd->size); memset(sd->data,marker+i,sd->size);
    }
    av_assert0(!av_channel_layout_custom_init(ch,4));
    for(int i=0;i<4;i++){
        ch->u.map[i].id=i;snprintf(ch->u.map[i].name,sizeof(ch->u.map[i].name),"c%d",marker+i);
    }
}
static void fill_par(AVCodecParameters *p, enum AVMediaType type, int large)
{
    p->codec_type=type;p->codec_id=AV_CODEC_ID_MJPEG;p->codec_tag=0x4d4a5047;
    p->bit_rate=INT64_C(19000000293);p->bits_per_coded_sample=12;p->bits_per_raw_sample=16;
    p->profile=61;p->level=23;p->format=7;p->width=103;p->height=57;
    p->sample_aspect_ratio=(AVRational){7,13};p->framerate=(AVRational){30000,1001};
    p->field_order=AV_FIELD_TB;p->color_range=AVCOL_RANGE_JPEG;p->color_primaries=AVCOL_PRI_BT2020;
    p->color_trc=AVCOL_TRC_IEC61966_2_1;p->color_space=AVCOL_SPC_BT2020_NCL;
    p->chroma_location=AVCHROMA_LOC_LEFT;p->video_delay=9;p->alpha_mode=1;
    p->sample_rate=44100;p->frame_size=320;p->block_align=33;p->initial_padding=17;
    p->trailing_padding=11;p->seek_preroll=14;
    fill_blobs(&p->extradata,&p->extradata_size,&p->coded_side_data,&p->nb_coded_side_data,&p->ch_layout,25,large);
}
static void fill_ctx(AVCodecContext *p, enum AVMediaType type, int large)
{
    p->codec_type=type;p->codec_id=AV_CODEC_ID_FLAC;p->codec_tag=13;
    p->bit_rate=-1523;p->bits_per_coded_sample=14;p->bits_per_raw_sample=21;
    p->profile=64;p->level=19;p->pix_fmt=AV_PIX_FMT_YUV422P;p->sample_fmt=AV_SAMPLE_FMT_FLTP;
    p->width=63;p->height=41;p->sample_aspect_ratio=(AVRational){2,3};p->framerate=(AVRational){5,9};
    p->field_order=AV_FIELD_BT;p->color_range=AVCOL_RANGE_MPEG;p->color_primaries=AVCOL_PRI_BT709;
    p->color_trc=AVCOL_TRC_LINEAR;p->colorspace=AVCOL_SPC_SMPTE240M;p->chroma_sample_location=AVCHROMA_LOC_TOP;
    p->has_b_frames=3;p->alpha_mode=2;p->sample_rate=48000;p->frame_size=160;p->block_align=8;
    p->delay=772;p->initial_padding=34;p->trailing_padding=25;p->seek_preroll=88;
    fill_blobs(&p->extradata,&p->extradata_size,&p->coded_side_data,&p->nb_coded_side_data,&p->ch_layout,69,large);
}
static void exercise(enum AVMediaType type, int direction, size_t limit, int large)
{
    AVCodecParameters *p=avcodec_parameters_alloc(),*other=avcodec_parameters_alloc();
    AVCodecContext *ctx=avcodec_alloc_context3(NULL);
    fill_par(p,type,large);fill_par(other,AVMEDIA_TYPE_DATA,0);fill_ctx(ctx,type,large);
    av_max_alloc(limit);
    int status;
    if (direction==0) status=avcodec_parameters_copy(other,p);
    else if(direction==1)status=avcodec_parameters_from_context(other,ctx);
    else status=avcodec_parameters_to_context(ctx,p);
    av_max_alloc(SIZE_MAX);
    printf("case %d/%d/%zu/%d status=%d ",type,direction,limit,large,status);
    if(direction==2)context(ctx); else parameters(other);
    if (!status) {
        const uint8_t *base = direction==1 ? ctx->extradata : p->extradata;
        const AVPacketSideData *old = direction==1 ? ctx->coded_side_data : p->coded_side_data;
        const uint8_t *fresh = direction==2 ? ctx->extradata : other->extradata;
        const AVPacketSideData *sides=direction==2 ? ctx->coded_side_data : other->coded_side_data;
        printf("independent %d %d %d\n",base!=fresh,sides!=old,old[1].data!=sides[1].data);
    }
    avcodec_free_context(&ctx);avcodec_parameters_free(&p);avcodec_parameters_free(&other);
}
static void empty_sides(void)
{
    AVCodecParameters *p=avcodec_parameters_alloc(),*d=avcodec_parameters_alloc();
    p->coded_side_data=av_calloc(2,sizeof(*p->coded_side_data));
    printf("allocated empty: %d ",avcodec_parameters_copy(d,p));parameters(d);
    p->nb_coded_side_data=2;p->coded_side_data[0].data=av_malloc(1);
    p->coded_side_data[0].type=AV_PKT_DATA_AFD;
    printf("null payload: %d ",avcodec_parameters_copy(d,p));parameters(d);
    avcodec_parameters_free(&d);avcodec_parameters_free(&p);
}
int main(void)
{
    AVCodecParameters *p=avcodec_parameters_alloc();
    parameters(p);fill_par(p,AVMEDIA_TYPE_VIDEO,0);printf("self-copy: %d ",avcodec_parameters_copy(p,p));parameters(p);
    avcodec_parameters_free(&p);avcodec_parameters_free(&p);
    for(int type=AVMEDIA_TYPE_UNKNOWN;type<=AVMEDIA_TYPE_ATTACHMENT;type++)
        for(int direction=0;direction<3;direction++)exercise(type,direction,SIZE_MAX,0);
    const size_t limits[]={1,70,80,100,136};
    for(int direction=0;direction<3;direction++)for(int t=0;t<2;t++)for(int i=0;i<5;i++)
        exercise(t?AVMEDIA_TYPE_AUDIO:AVMEDIA_TYPE_VIDEO,direction,limits[i],i%2);
    empty_sides();return 0;
}
