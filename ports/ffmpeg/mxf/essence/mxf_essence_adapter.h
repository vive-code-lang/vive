/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_MXF_ESSENCE_LOCAL
#include VIVE_MXF_ESSENCE_LOCAL
#else
#include "mxf_essence.h"
#endif

typedef struct MXFEssenceRead {
    AVFormatContext *s;
    AVIOContext *pb;
    AVPacket *pkt;
    KLVPacket *klv;
    uint8_t iv[16], check[16];
} MXFEssenceRead;
static MXFEssenceRead *mxf_essence(uint64_t h) { return (MXFEssenceRead *)(uintptr_t)h; }

bool ff_vive_mxf_essence_read(uint64_t h,uint64_t bits,uint64_t *v)
{
    AVIOContext *pb=mxf_essence(h)->pb;
    switch(bits) {
    case 8: *v=avio_r8(pb);break;
    case 16: *v=avio_rb16(pb);break;
    case 32: *v=avio_rb32(pb);break;
    default: *v=avio_rb64(pb);break;
    }
    return true;
}
bool ff_vive_mxf_essence_tell(uint64_t h,uint64_t *v){*v=avio_tell(mxf_essence(h)->pb);return true;}
bool ff_vive_mxf_essence_skip(uint64_t h,uint64_t n){avio_skip(mxf_essence(h)->pb,n);return true;}
bool ff_vive_mxf_essence_packet(uint64_t h,uint64_t n,uint64_t *v)
{
    MXFEssenceRead *j=mxf_essence(h);*v=av_get_packet(j->pb,j->pkt,n);return true;
}
bool ff_vive_mxf_essence_shrink(uint64_t h,uint64_t n){av_shrink_packet(mxf_essence(h)->pkt,n);return true;}
bool ff_vive_mxf_essence_issue(uint64_t h,uint64_t kind,uint64_t a,uint64_t b)
{
    AVFormatContext *s=mxf_essence(h)->s;
    switch (kind) {
    case 0:av_log(s,AV_LOG_WARNING,"unsupported multiple ANC packets (%d) per KLV packet\n",(int)a);break;
    case 1:av_log(s,AV_LOG_ERROR,"error reading s436m packet %"PRId64"\n",(int64_t)a);break;
    case 2:av_log(s,AV_LOG_WARNING,"unsupported s436m 10 bit sample coding\n");break;
    case 3:av_log(s,AV_LOG_WARNING,"unsupported did or sdid: %x %x\n",(int)a,(int)b);break;
    case 4:av_log(s,AV_LOG_ERROR,"wrong cdp identifier %x\n",(int)a);break;
    case 5:av_log(s,AV_LOG_ERROR,"wrong cdp data section %x\n",(int)a);break;
    case 6:av_log(s,AV_LOG_ERROR,"wrong cdp size %d cc count %d\n",(int)a,(int)b);break;
    case 7:av_log(s,AV_LOG_ERROR,"wrong cdp footer section %x\n",(int)a);break;
    case 8:av_log(s,AV_LOG_ERROR,"probably incorrect decryption key\n");break;
    }
    return true;
}
bool ff_vive_mxf_unpack_aes3(uint64_t h,uint64_t channels,uint64_t depth,uint64_t *v)
{
    AVPacket *p=mxf_essence(h)->pkt;
    return vive_mxf_aes3_unpack(p->data,p->size,channels,depth,v);
}

bool ff_vive_mxf_essence_aes_init(uint64_t h,uint64_t *ret)
{
    AVFormatContext *s=mxf_essence(h)->s;MXFContext *mxf=s->priv_data;*ret=0;
    if (!mxf->aesc && s->key && s->keylen==16) {
        mxf->aesc=av_aes_alloc();
        if (!mxf->aesc) *ret=AVERROR(ENOMEM);
        else av_aes_init(mxf->aesc,s->key,128,1);
    }
    return true;
}
bool ff_vive_mxf_essence_ber(uint64_t h,uint64_t *v){*v=klv_decode_ber_length(mxf_essence(h)->pb,NULL);return true;}
bool ff_vive_mxf_essence_source_key(uint64_t h,uint64_t *v)
{
    MXFEssenceRead *j=mxf_essence(h);avio_read(j->pb,j->klv->key,16);
    *v=IS_KLV_KEY(j->klv,mxf_essence_element_key);return true;
}
bool ff_vive_mxf_essence_index(uint64_t h,uint64_t *v)
{
    MXFEssenceRead *j=mxf_essence(h);MXFContext *mxf=j->s->priv_data;
    *v=mxf_get_stream_index(j->s,j->klv,find_body_sid_by_absolute_offset(mxf,j->klv->offset));
    return true;
}
bool ff_vive_mxf_essence_iv(uint64_t h){MXFEssenceRead *j=mxf_essence(h);avio_read(j->pb,j->iv,16);return true;}
bool ff_vive_mxf_essence_check_read(uint64_t h,uint64_t *ret)
{
    MXFEssenceRead *j=mxf_essence(h);*ret=ffio_read_size(j->pb,j->check,16);return true;
}
bool ff_vive_mxf_essence_check_block(uint64_t h,uint64_t *a,uint64_t *b)
{
    MXFEssenceRead *j=mxf_essence(h);MXFContext *mxf=j->s->priv_data;
    if(mxf->aesc)av_aes_crypt(mxf->aesc,j->check,j->check,1,j->iv,1);
    *a=AV_RB64(j->check);*b=AV_RB64(j->check+8);return true;
}
bool ff_vive_mxf_essence_decrypt(uint64_t h,uint64_t off,uint64_t n)
{
    MXFEssenceRead *j=mxf_essence(h);MXFContext *mxf=j->s->priv_data;
    if(mxf->aesc)av_aes_crypt(mxf->aesc,j->pkt->data+off,j->pkt->data+off,n,j->iv,1);
    return true;
}
bool ff_vive_mxf_essence_stream(uint64_t h,uint64_t i){mxf_essence(h)->pkt->stream_index=i;return true;}

static int mxf_get_eia608_packet(AVFormatContext *s,AVStream *st,AVPacket *pkt,int64_t length)
{
    MXFEssenceRead j={.s=s,.pb=s->pb,.pkt=pkt};uint64_t ret;
    av_assert0(vive_mxf_eia608_packet((uintptr_t)&j,length,AVERROR_INVALIDDATA,&ret));return (int)ret;
}
static int mxf_get_d10_aes3_packet(AVIOContext *pb,AVStream *st,AVPacket *pkt,int64_t length)
{
    MXFEssenceRead j={.pb=pb,.pkt=pkt};uint64_t ret;
    av_assert0(vive_mxf_aes3_packet((uintptr_t)&j,length,st->codecpar->ch_layout.nb_channels,
               st->codecpar->bits_per_coded_sample,AVERROR_INVALIDDATA,&ret));return (int)ret;
}
static int mxf_decrypt_triplet(AVFormatContext *s,AVPacket *pkt,KLVPacket *klv)
{
    MXFEssenceRead j={.s=s,.pb=s->pb,.pkt=pkt,.klv=klv};uint64_t ret;
    av_assert0(vive_mxf_encrypted_triplet((uintptr_t)&j,klv->length,AVERROR_INVALIDDATA,&ret));return (int)ret;
}
