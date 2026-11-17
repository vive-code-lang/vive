/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ape_decode_exports.h"

typedef struct APEStore {
    uint8_t *data;
    unsigned capacity;
} APEStore;
typedef struct APEContext {
    const AVClass *class;
    int blocks_per_loop;
    unsigned version, level, flags, channels, depth, frameflags, remaining;
    int mode;
    uint32_t crc, crc_state;
    size_t length, split;
    APEStore packet, planes[2];
    uint8_t *filter[3];
    size_t filter_bytes[3];
    uint64_t cursor[3][2], average[3][2];
    uint8_t model[36], predictor[4696];
} APEContext;
typedef struct APEJob {
    AVCodecContext *av;
    APEContext *s;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
} APEJob;
typedef struct APESpan { uint8_t *data; size_t size; } APESpan;
static APEJob *ape_job(uint64_t h) { return (void *)(uintptr_t)h; }
static APESpan ape_plane(APEContext *s, unsigned bank, unsigned ch)
{
    APEStore *v = &s->planes[bank];
    if (!v->data) return (APESpan){ 0 };
    return ch ? (APESpan){v->data+s->split, v->capacity-s->split}
              : (APESpan){v->data,s->split};
}
static APESpan ape_frame_plane(AVFrame *frame,unsigned ch)
{
    if (ch >= frame->ch_layout.nb_channels || !frame->extended_data) return (APESpan){0};
    uint8_t *p = frame->extended_data[ch];
    AVBufferRef *owner = p ? av_frame_get_plane_buffer(frame,ch) : NULL;
    if (!owner) return (APESpan){0};
    uintptr_t offset = (uintptr_t)p-(uintptr_t)owner->data;
    if (offset>owner->size) return (APESpan){0};
    return (APESpan){p, FFMIN(owner->size-offset,(size_t)frame->linesize[0])};
}
static size_t ape_packet_span(const AVPacket *p)
{
    if (!p->data || p->size < 0) return 0;
    if (!p->buf) return p->size;
    uintptr_t offset=(uintptr_t)p->data-(uintptr_t)p->buf->data;
    return offset<=p->buf->size ? FFMIN((size_t)p->size,p->buf->size-offset) : 0;
}

bool ff_vive_ape_log(uint64_t raw,uint64_t event,uint64_t arg)
{
    APEJob *j=ape_job(raw);
    switch(event) {
    case 0: av_log(j->av,AV_LOG_ERROR,"Incorrect extradata\n");break;
    case 1: av_log(j->av,AV_LOG_ERROR,"Only mono and stereo is supported\n");break;
    case 2: avpriv_request_sample(j->av,"%d bits per coded sample",(int)arg);break;
    case 3: av_log(j->av,AV_LOG_VERBOSE,"Compression Level: %u - Flags: %u\n",(unsigned)arg,j->s->flags);break;
    case 4: av_log(j->av,AV_LOG_ERROR,"Incorrect compression level %u\n",(unsigned)arg);break;
    case 5: av_log(j->av,AV_LOG_ERROR,"Packet is too small\n");break;
    case 6: av_log(j->av,AV_LOG_WARNING,"packet size is not a multiple of 4. extra bytes at the end will be skipped.\n");break;
    case 7: av_log(j->av,AV_LOG_ERROR,"Incorrect offset passed\n");break;
    case 8: av_log(j->av,AV_LOG_ERROR,"Invalid sample count: %u.\n",(unsigned)arg);break;
    case 9: av_log(j->av,AV_LOG_ERROR,"Error reading frame header\n");break;
    case 10: av_log(j->av,AV_LOG_DEBUG,"pure silence mono\n");break;
    case 11: av_log(j->av,AV_LOG_DEBUG,"pure silence stereo\n");break;
    case 12: av_log(j->av,AV_LOG_VERBOSE,"Interim mode: %d\n",(int)arg);break;
    case 13: av_log(j->av,AV_LOG_ERROR,"Error decoding frame\n");break;
    case 14: av_log(j->av,AV_LOG_ERROR,"CRC mismatch! Previously decoded frames may have been affected as well.\n");break;
    case 15: av_log(j->av,AV_LOG_ERROR,"Too many bits: %u\n",(unsigned)arg);break;
    }
    return true;
}
bool ff_vive_ape_depth(uint64_t raw,uint64_t depth) { APEJob *j=ape_job(raw);j->s->depth=j->av->bits_per_raw_sample=depth;return true; }
bool ff_vive_ape_format(uint64_t raw,uint64_t fmt,uint64_t mode) { APEJob *j=ape_job(raw);j->av->sample_fmt=fmt;j->s->mode=(int)mode;return true; }
bool ff_vive_ape_config(uint64_t raw,uint64_t channels,uint64_t version,uint64_t level,uint64_t flags)
{
    APEContext *s=ape_job(raw)->s;s->channels=channels;s->version=version;s->level=level;s->flags=flags;return true;
}
bool ff_vive_ape_filter_alloc(uint64_t raw,uint64_t i,uint64_t size,uint64_t *status)
{
    APEContext *s=ape_job(raw)->s;s->filter[i]=av_malloc(size);s->filter_bytes[i]=size;
    *status=s->filter[i]?0:AVERROR(ENOMEM);return true;
}
bool ff_vive_ape_layout(uint64_t raw,uint64_t count)
{
    AVCodecContext *av=ape_job(raw)->av;av_channel_layout_uninit(&av->ch_layout);av_channel_layout_default(&av->ch_layout,count);return true;
}
bool ff_vive_ape_filter_free(uint64_t raw,uint64_t i)
{
    APEContext *s=ape_job(raw)->s;av_freep(&s->filter[i]);s->filter_bytes[i]=0;return true;
}
bool ff_vive_ape_plane_free(uint64_t raw,uint64_t bank)
{
    APEStore *p=&ape_job(raw)->s->planes[bank];av_freep(&p->data);p->capacity=0;return true;
}
bool ff_vive_ape_data_free(uint64_t raw)
{
    APEStore *p=&ape_job(raw)->s->packet;av_freep(&p->data);p->capacity=0;return true;
}
bool ff_vive_ape_data_alloc(uint64_t raw,uint64_t size,uint64_t *code)
{
    APEContext *s=ape_job(raw)->s;av_fast_padded_malloc(&s->packet.data,&s->packet.capacity,size);
    s->length=size;*code=s->packet.data?0:AVERROR(ENOMEM);return true;
}
bool ff_vive_ape_packet_header(uint64_t raw,uint64_t aligned,uint64_t size,uint64_t *count,uint64_t *flags,uint64_t *crc,uint64_t *issue)
{
    APEJob *j=ape_job(raw);APEContext *s=j->s;
    return vive_ape_packet_header(j->packet->data,ape_packet_span(j->packet),s->packet.data,s->packet.capacity,s->model,sizeof(s->model),aligned,size,s->version,count,flags,crc,issue);
}
bool ff_vive_ape_init_frame(uint64_t raw,uint64_t flags,uint64_t crc,uint64_t prior)
{
    APEContext *s=ape_job(raw)->s;s->frameflags=flags;s->crc=crc;s->crc_state=prior;
    return vive_ape_predict_init(s->predictor,sizeof(s->predictor),s->version,s->level);
}
bool ff_vive_ape_filter_reset(uint64_t raw,uint64_t i,uint64_t extent,uint64_t clear,uint64_t zero)
{
    APEContext *s=ape_job(raw)->s;s->cursor[i][0]=s->cursor[i][1]=zero;s->average[i][0]=s->average[i][1]=zero;
    return vive_ape_reset_filter(s->filter[i],s->filter_bytes[i],extent,clear);
}
bool ff_vive_ape_remaining(uint64_t raw,uint64_t value) {ape_job(raw)->s->remaining=value;return true;}
bool ff_vive_ape_frame_alloc(uint64_t raw,uint64_t count,uint64_t *status)
{
    APEJob *j=ape_job(raw);j->frame->nb_samples=count;*status=ff_get_buffer(j->av,j->frame,0);return true;
}
bool ff_vive_ape_frame_drop(uint64_t raw) {av_frame_unref(ape_job(raw)->frame);return true;}
bool ff_vive_ape_got(uint64_t raw,uint64_t value) {*ape_job(raw)->got=value;return true;}
bool ff_vive_ape_buffers(uint64_t raw,uint64_t bank,uint64_t stride,uint64_t bytes,uint64_t *code)
{
    APEContext *s=ape_job(raw)->s;APEStore *p=&s->planes[bank];av_fast_malloc(&p->data,&p->capacity,bytes);
    *code=p->data?0:AVERROR(ENOMEM);if(p->data)memset(p->data,0,bytes);s->split=stride;return true;
}
bool ff_vive_ape_entropy(uint64_t raw,uint64_t channels,uint64_t count)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1);
    return vive_ape_entropy_group(s->packet.data,s->packet.capacity,a.data,a.size,b.data,b.size,s->model,sizeof(s->model),s->length,s->version,channels,count,HAVE_BIGENDIAN,raw);
}
bool ff_vive_ape_nn(uint64_t raw,uint64_t index,uint64_t ch,uint64_t count,uint64_t order,uint64_t shift,uint64_t extent)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,ch);
    size_t offset=ch*extent;
    if(offset>s->filter_bytes[index])return false;
    return vive_ape_nn_filter(s->filter[index]+offset,FFMIN(extent,s->filter_bytes[index]-offset),a.data,a.size,count,order,shift,s->version,s->cursor[index][ch],s->average[index][ch],HAVE_BIGENDIAN,&s->cursor[index][ch],&s->average[index][ch]);
}
bool ff_vive_ape_old(uint64_t raw,uint64_t channels,uint64_t count)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1);uint8_t scratch[256*sizeof(int32_t)];
    return vive_ape_predict_legacy(s->predictor,sizeof(s->predictor),a.data,a.size,b.data,b.size,scratch,sizeof(scratch),count,channels,s->version,s->level,HAVE_BIGENDIAN);
}
bool ff_vive_ape_3930(uint64_t raw,uint64_t channels,uint64_t count)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1);
    return vive_ape_predict_3930(s->predictor,sizeof(s->predictor),a.data,a.size,b.data,b.size,count,channels,HAVE_BIGENDIAN);
}
bool ff_vive_ape_3950_mono(uint64_t raw,uint64_t count)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0);
    return vive_ape_predict_3950_mono(s->predictor,sizeof(s->predictor),a.data,a.size,count,HAVE_BIGENDIAN);
}
bool ff_vive_ape_3950_stereo(uint64_t raw,uint64_t count,uint64_t *mode)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1),c=ape_plane(s,1,0),d=ape_plane(s,1,1);uint8_t shadow[sizeof(s->predictor)];
    return vive_ape_predict_3950_stereo(s->predictor,sizeof(s->predictor),shadow,sizeof(shadow),a.data,a.size,b.data,b.size,c.data,c.size,d.data,d.size,count,HAVE_BIGENDIAN,(uint64_t)(int64_t)s->mode,mode);
}
bool ff_vive_ape_mode(uint64_t raw,uint64_t value){ape_job(raw)->s->mode=(int)value;return true;}
bool ff_vive_ape_duplicate(uint64_t raw,uint64_t size)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1);return vive_ape_pseudo_copy(a.data,a.size,b.data,b.size,size);
}
bool ff_vive_ape_decorrelate(uint64_t raw,uint64_t count)
{
    APEContext *s=ape_job(raw)->s;APESpan a=ape_plane(s,0,0),b=ape_plane(s,0,1);return vive_ape_decorrelate(a.data,a.size,b.data,b.size,count,HAVE_BIGENDIAN);
}
bool ff_vive_ape_output(uint64_t raw,uint64_t channel,uint64_t count)
{
    APEJob *j=ape_job(raw);APESpan a=ape_plane(j->s,0,channel),b=ape_frame_plane(j->frame,channel);
    return vive_ape_output_plane(a.data,a.size,b.data,b.size,count,j->s->depth,HAVE_BIGENDIAN);
}
bool ff_vive_ape_crc(uint64_t raw,uint64_t count,uint64_t *crc,uint64_t *expected)
{
    APEJob *j=ape_job(raw);APEContext *s=j->s;APESpan a=ape_frame_plane(j->frame,0),b=ape_frame_plane(j->frame,1);
    *expected=s->crc;return vive_ape_pcm_crc(a.data,a.size,b.data,b.size,count,s->depth,s->channels,HAVE_BIGENDIAN,s->crc_state,crc);
}
bool ff_vive_ape_save_crc(uint64_t raw,uint64_t crc){ape_job(raw)->s->crc_state=crc;return true;}

static av_cold int ape_decode_init(AVCodecContext *av)
{
    APEJob j={.av=av,.s=av->priv_data};uint64_t status;
    if(!vive_ape_decoder_open((uintptr_t)&j,av->extradata,av->extradata_size,av->ch_layout.nb_channels,av->bits_per_coded_sample,
                              AV_SAMPLE_FMT_U8P,AV_SAMPLE_FMT_S16P,AV_SAMPLE_FMT_S32P,AVERROR_INVALIDDATA,AVERROR_PATCHWELCOME,AVERROR(EINVAL),&status))return AVERROR_INVALIDDATA;
    return (int)status;
}
static av_cold int ape_decode_close(AVCodecContext *av)
{
    APEJob j={.av=av,.s=av->priv_data};return vive_ape_decoder_close((uintptr_t)&j)?0:AVERROR_INVALIDDATA;
}
static av_cold void ape_flush(AVCodecContext *av) { APEJob j={.av=av,.s=av->priv_data};vive_ape_decoder_flush((uintptr_t)&j); }
static int ape_decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *packet)
{
    APEJob j={.av=av,.s=av->priv_data,.frame=frame,.packet=packet,.got=got};APEContext *s=j.s;uint64_t status;
    if(!vive_ape_decoder_receive((uintptr_t)&j,packet->size,s->remaining,s->version,s->level,s->channels,(uint64_t)(int64_t)s->mode,s->blocks_per_loop,s->frameflags,s->packet.data!=NULL,
                                 av->err_recognition,AV_EF_CRCCHECK,AV_EF_EXPLODE,AVERROR_INVALIDDATA,&status))return AVERROR_INVALIDDATA;
    return (int)status;
}
