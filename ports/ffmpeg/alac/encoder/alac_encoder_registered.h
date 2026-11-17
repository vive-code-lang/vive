/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "alac_encoder_exports.h"
#include "libavcodec/internal.h"
#include "lpc_arithmetic.h"
#ifdef VIVE_ALAC_ENC_TESTS
#include <stdlib.h>
#endif

typedef struct {
    const AVClass *class;
    int min_prediction_order,max_prediction_order;
    int level, depth, max_coded_frame_size;
    unsigned arithmetic;
    int32_t samples[2][DEFAULT_FRAME_SIZE],residual[2][DEFAULT_FRAME_SIZE];
    uint8_t coeffs[2][(ALAC_MAX_LPC_ORDER+1)*4],working[(ALAC_MAX_LPC_ORDER+1)*4];
    uint8_t *analysis;
    size_t analysis_size;
    uint64_t analysis_count;
} AlacEncodeContext;
typedef struct {
    AVCodecContext *ctx;
    AlacEncodeContext *s;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
    uint8_t *cookie;
    unsigned planes[2];
    size_t capacity, cookie_extent;
} ALACEncodeJob;
typedef struct {const uint8_t *data;size_t size;} ALACInput;
static ALACEncodeJob *encoder_job(uint64_t raw){return (void *)(uintptr_t)raw;}
static ALACInput input_plane(ALACEncodeJob *j,unsigned ch)
{
    const AVFrame *f=j->frame;unsigned index=j->planes[ch];
    if(!f->extended_data || !f->extended_data[index])return (ALACInput){0};
    const uint8_t *p=f->extended_data[index];const AVBufferRef *ref=av_frame_get_plane_buffer(f,index);
    size_t size=f->linesize[0]<0?0:f->linesize[0];
    if(ref){uintptr_t off=(uintptr_t)p-(uintptr_t)ref->data;if(off>ref->size)return (ALACInput){0};size=FFMIN(size,ref->size-off);}
#ifdef VIVE_ALAC_ENC_TESTS
    if(getenv("VIVE_ALAC_ENC_INPUT_SHORT"))size=FFMIN(size,(size_t)f->nb_samples*av_get_bytes_per_sample(f->format)-1);
#endif
    return (ALACInput){p,size};
}
bool ff_vive_alac_enc_config(uint64_t raw,uint64_t depth,uint64_t level,uint64_t capacity,uint64_t frames,uint64_t warning)
{
    ALACEncodeJob *j=encoder_job(raw);j->ctx->frame_size=frames;j->ctx->bits_per_raw_sample=depth;
    j->s->depth=depth;j->s->level=level;j->s->max_coded_frame_size=capacity;
    if(warning)av_log(j->ctx,AV_LOG_WARNING,"encoding as 24 bits-per-sample\n");
    return true;
}
bool ff_vive_alac_enc_cookie_alloc(uint64_t raw,uint64_t bytes,uint64_t *code)
{
    ALACEncodeJob *j=encoder_job(raw);j->cookie=av_mallocz(bytes);j->cookie_extent=bytes;*code=j->cookie?0:AVERROR(ENOMEM);return true;
}
bool ff_vive_alac_enc_cookie_fill(uint64_t raw,uint64_t ch,uint64_t depth,uint64_t level,uint64_t capacity,uint64_t rate,uint64_t size)
{
    ALACEncodeJob *j=encoder_job(raw);size_t n=FFMIN(size,j->cookie_extent);
#ifdef VIVE_ALAC_ENC_TESTS
    if(getenv("VIVE_ALAC_ENC_COOKIE_SHORT"))n--;
#endif
    return vive_alac_encode_cookie(j->cookie,n,ch,depth,level,capacity,rate);
}
bool ff_vive_alac_enc_cookie_attach(uint64_t raw,uint64_t size)
{
    ALACEncodeJob *j=encoder_job(raw);j->ctx->extradata=j->cookie;j->ctx->extradata_size=size;j->cookie=NULL;return true;
}
bool ff_vive_alac_enc_cookie_free(uint64_t raw){av_freep(&encoder_job(raw)->cookie);return true;}
bool ff_vive_alac_enc_order_error(uint64_t raw)
{
    ALACEncodeJob *j=encoder_job(raw);av_log(j->ctx,AV_LOG_ERROR,"invalid prediction orders: min=%d max=%d\n",j->s->min_prediction_order,j->s->max_prediction_order);return true;
}
bool ff_vive_alac_enc_analysis_open(uint64_t raw, uint64_t count, uint64_t maximum, uint64_t *code)
{
    AlacEncodeContext *s = encoder_job(raw)->s;
    s->analysis_size = 18448 + 8 * count;
    s->analysis = av_mallocz(s->analysis_size);
    s->analysis_count = count;
    s->arithmetic = vive_lpc_arithmetic(maximum);
    *code = s->analysis ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_alac_enc_analysis_keep(uint64_t raw)
{
    return encoder_job(raw)->s->analysis != NULL;
}

bool ff_vive_alac_enc_analysis_end(uint64_t raw)
{
    av_freep(&encoder_job(raw)->s->analysis);
    return true;
}

bool ff_vive_alac_enc_model_state(uint64_t raw, uint64_t *count, uint64_t *maximum)
{
    AlacEncodeContext *s = encoder_job(raw)->s;
    *count = s->analysis ? s->analysis_count : UINT64_MAX;
    *maximum = s->max_prediction_order;
    return true;
}

bool ff_vive_alac_enc_estimated(uint64_t raw, uint64_t channel, uint64_t count,
                                uint64_t *order, uint64_t *shift)
{
    AlacEncodeContext *s = encoder_job(raw)->s;
    uint8_t coefs[MAX_LPC_ORDER * MAX_LPC_ORDER * sizeof(int32_t)];
    uint8_t shifts[MAX_LPC_ORDER * sizeof(int32_t)];
    size_t workspace = s->analysis_size;
#ifdef VIVE_ALAC_ENC_TESTS
    if (getenv("VIVE_ALAC_ENC_WINDOW_SHORT"))
        --workspace;
#endif
    return vive_alac_choose_model((const uint8_t *)s->samples[channel], count * 4,
                                  coefs, sizeof(coefs), shifts, sizeof(shifts),
                                  s->analysis, workspace,
                                  s->coeffs[channel], sizeof(s->coeffs[channel]),
                                  count, s->min_prediction_order, s->max_prediction_order,
                                  s->arithmetic, order, shift);
}

bool ff_vive_alac_enc_packet_alloc(uint64_t raw,uint64_t size,uint64_t *code)
{
    ALACEncodeJob *j=encoder_job(raw);*code=ff_alloc_packet(j->ctx,j->packet,size);
    if(!*code){
        size_t extent=j->ctx->internal->byte_buffer_size;
        if(j->packet->buf){
            uintptr_t off=(uintptr_t)j->packet->data-(uintptr_t)j->packet->buf->data;
            extent=off<=j->packet->buf->size?j->packet->buf->size-off:0;
        }
        j->capacity=FFMIN(extent,(size_t)j->packet->size);
    }
#ifdef VIVE_ALAC_ENC_TESTS
    if(!*code && getenv("VIVE_ALAC_ENC_PACKET_SHORT"))j->capacity=3;
#endif
    return true;
}
bool ff_vive_alac_enc_packet_publish(uint64_t raw,uint64_t size){ALACEncodeJob *j=encoder_job(raw);j->packet->size=size;*j->got=1;return true;}
bool ff_vive_alac_enc_packet_free(uint64_t raw){av_packet_unref(encoder_job(raw)->packet);return true;}
bool ff_vive_alac_enc_packet_write(uint64_t raw,uint64_t plain,uint64_t capacity,uint64_t *used,uint64_t *code)
{
    ALACEncodeJob *j=encoder_job(raw);int ch=j->ctx->ch_layout.nb_channels;
    return vive_alac_encode_groups(raw,(const uint8_t *)ff_alac_channel_elements,sizeof(ff_alac_channel_elements),
           &ff_alac_channel_layout_offsets[0][0],sizeof(ff_alac_channel_layout_offsets),sizeof(ff_alac_channel_elements[0]),sizeof(ff_alac_channel_layout_offsets[0]),ch,j->frame->nb_samples,j->s->depth,j->s->level,plain,HAVE_BIGENDIAN,capacity,used,code);
}
bool ff_vive_alac_enc_bind(uint64_t raw,uint64_t a,uint64_t b){ALACEncodeJob *j=encoder_job(raw);j->planes[0]=a;j->planes[1]=b;return true;}
bool ff_vive_alac_enc_header(uint64_t raw,uint64_t pos,uint64_t tag,uint64_t instance,uint64_t n,uint64_t extra,uint64_t plain,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_element_header(j->packet->data,j->capacity,pos,tag,instance,n,extra,plain,next);
}
bool ff_vive_alac_enc_verbatim(uint64_t raw,uint64_t pos,uint64_t n,uint64_t ch,uint64_t depth,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);ALACInput l=input_plane(j,0),r=input_plane(j,1);
    return vive_alac_verbatim_samples(j->packet->data,j->capacity,l.data,l.size,r.data,r.size,pos,n,ch,depth,HAVE_BIGENDIAN,next);
}
bool ff_vive_alac_enc_prepare(uint64_t raw,uint64_t ch,uint64_t n,uint64_t depth,uint64_t extra)
{
    ALACEncodeJob *j=encoder_job(raw);ALACInput in=input_plane(j,ch);
    return vive_alac_prepare_samples(in.data,in.size,(uint8_t *)j->s->samples[ch],sizeof(j->s->samples[ch]),(uint8_t *)j->s->residual[ch],sizeof(j->s->residual[ch]),n,depth,extra,HAVE_BIGENDIAN);
}
bool ff_vive_alac_enc_stereo(uint64_t raw,uint64_t n,uint64_t *shift,uint64_t *weight)
{
    AlacEncodeContext *s=encoder_job(raw)->s;return vive_alac_stereo_mode((uint8_t *)s->samples[0],sizeof(s->samples[0]),(uint8_t *)s->samples[1],sizeof(s->samples[1]),n,shift,weight);
}
bool ff_vive_alac_enc_descriptor(uint64_t raw,uint64_t pos,uint64_t shift,uint64_t weight,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_stereo_header(j->packet->data,j->capacity,pos,shift,weight,next);
}
bool ff_vive_alac_enc_fixed(uint64_t raw,uint64_t ch,uint64_t *order,uint64_t *quant)
{
    AlacEncodeContext *s=encoder_job(raw)->s;return vive_alac_fixed_coefficients(s->coeffs[ch],sizeof(s->coeffs[ch]),order,quant);
}
bool ff_vive_alac_enc_coefficients(uint64_t raw,uint64_t ch,uint64_t pos,uint64_t order,uint64_t quant,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_write_coefficients(j->packet->data,j->capacity,j->s->coeffs[ch],sizeof(j->s->coeffs[ch]),pos,order,quant,next);
}
bool ff_vive_alac_enc_low(uint64_t raw,uint64_t pos,uint64_t n,uint64_t ch,uint64_t width,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_write_low(j->packet->data,j->capacity,(uint8_t *)j->s->residual[0],sizeof(j->s->residual[0]),
           (uint8_t *)j->s->residual[1],sizeof(j->s->residual[1]),pos,n,ch,width,next);
}
bool ff_vive_alac_enc_predict(uint64_t raw,uint64_t ch,uint64_t n,uint64_t width,uint64_t order,uint64_t quant)
{
    AlacEncodeContext *s=encoder_job(raw)->s;size_t extent=sizeof(s->working);
#ifdef VIVE_ALAC_ENC_TESTS
    if(getenv("VIVE_ALAC_ENC_WORK_SHORT"))extent=order*4-1;
#endif
    return vive_alac_encode_predict((uint8_t *)s->samples[ch],sizeof(s->samples[ch]),(uint8_t *)s->residual[ch],sizeof(s->residual[ch]),s->coeffs[ch],sizeof(s->coeffs[ch]),s->working,extent,n,width,order,quant);
}
bool ff_vive_alac_enc_rice(uint64_t raw,uint64_t ch,uint64_t pos,uint64_t n,uint64_t width,uint64_t *next)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_encode_residuals(j->packet->data,j->capacity,(uint8_t *)j->s->residual[ch],sizeof(j->s->residual[ch]),pos,n,width,next);
}
bool ff_vive_alac_enc_end(uint64_t raw,uint64_t pos,uint64_t *used)
{
    ALACEncodeJob *j=encoder_job(raw);return vive_alac_end_packet(j->packet->data,j->capacity,pos,used);
}
static av_cold int alac_encode_init(AVCodecContext *ctx)
{
    ALACEncodeJob j={.ctx=ctx,.s=ctx->priv_data};uint64_t status;
    return vive_alac_encoder_init((uintptr_t)&j,ctx->sample_fmt==AV_SAMPLE_FMT_S32P,ctx->bits_per_raw_sample,(int64_t)ctx->compression_level,
        ctx->ch_layout.nb_channels,ctx->sample_rate,j.s->min_prediction_order,j.s->max_prediction_order,AV_INPUT_BUFFER_PADDING_SIZE,AVERROR(EINVAL),AVERROR_EXTERNAL,&status)?(int)(int64_t)status:AVERROR_EXTERNAL;
}
static int alac_encode_frame(AVCodecContext *ctx,AVPacket *pkt,const AVFrame *frame,int *got)
{
    ALACEncodeJob j={.ctx=ctx,.s=ctx->priv_data,.packet=pkt,.frame=frame,.got=got};uint64_t status;
    return vive_alac_encoder_send((uintptr_t)&j,frame->nb_samples,ctx->ch_layout.nb_channels,j.s->depth,j.s->level,j.s->max_coded_frame_size,AVERROR(EINVAL),AVERROR_EXTERNAL,&status)?(int)(int64_t)status:AVERROR_EXTERNAL;
}
static av_cold int alac_encode_close(AVCodecContext *ctx)
{
    ALACEncodeJob j={.ctx=ctx,.s=ctx->priv_data};return vive_alac_encoder_close((uintptr_t)&j)?0:AVERROR_EXTERNAL;
}
