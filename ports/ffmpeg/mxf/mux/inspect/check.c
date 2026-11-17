/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile once with the original 8.1.1 mxfenc.c and once with its Surface hooks. */
#include "mxfenc.c"
#include "libavcodec/put_bits.h"
#include "libavutil/md5.h"

static uint8_t *data;
static uint8_t extra[128];
static unsigned rng = 42;
static unsigned next(void) { return rng = rng * UINT32_C(1664525) + UINT32_C(1013904223); }
static void ue(PutBitContext *pb, unsigned x)
{
    int n = av_log2(x + 1);
    put_bits(pb, 2*n+1, x+1);
}
static int sps(uint8_t *dst,unsigned profile,unsigned intra,unsigned frame,unsigned ar)
{
    uint8_t src[64]={0}; PutBitContext pb; init_put_bits(&pb,src,sizeof(src));
    put_bits(&pb,8,profile); put_bits(&pb,8,intra?0x10:0); put_bits(&pb,8,40); ue(&pb,0);
    if (profile==100 || profile==110 || profile==122 || profile==244 || profile==44) {
        ue(&pb,1); ue(&pb,0); ue(&pb,0); put_bits(&pb,2,0);
    }
    ue(&pb,0); ue(&pb,0); ue(&pb,0); ue(&pb,2); put_bits(&pb,1,0); ue(&pb,5); ue(&pb,3);
    put_bits(&pb,1,frame); if (!frame) put_bits(&pb,1,0);
    put_bits(&pb,1,1); put_bits(&pb,1,0); put_bits(&pb,1,1); put_bits(&pb,1,1); put_bits(&pb,8,ar);
    if (ar==255) { put_bits(&pb,16,19); put_bits(&pb,16,11); }
    put_bits(&pb,1,1); flush_put_bits(&pb);
    int out=0; for (int i=0;i<put_bytes_output(&pb);i++) {
        if (out>=2 && !dst[out-1] && !dst[out-2] && src[i]<=3) dst[out++]=3;
        dst[out++]=src[i];
    }
    return out;
}
static void range_uint(RangeCoder *c,uint8_t *states,unsigned value)
{
    put_rac(c,states,!value); if (!value) return;
    int e=av_log2(value);
    for (int k=0;k<e;k++) put_rac(c,states+1+FFMIN(k,9),1);
    put_rac(c,states+1+FFMIN(e,9),0);
    for (int k=e-1;k>=0;k--) put_rac(c,states+22+FFMIN(k,9),(value>>k)&1);
}
static int ffv1_record(uint8_t *dst,int config,unsigned v,unsigned m)
{
    RangeCoder c; uint8_t states[32],key=128; memset(states,128,sizeof(states));
    ff_init_range_encoder(&c,dst,64); ff_build_rac_states(&c,214748364,248);
    if (!config) put_rac(&c,&key,v&1);
    range_uint(&c,states,v);
    if (config && v<=4) range_uint(&c,states,m);
    return ff_rac_terminate(&c,0);
}
static const uint8_t* label(const UID *u) { static const UID empty={0}; return u ? *u : empty; }
static void report(int kind,int i,int rc,MXFContext *m,MXFStreamContext *sc,AVCodecParameters *p,MXFIndexEntry *e)
{
    uint8_t labels[48],digest[16]; char hex[33];
    memcpy(labels,label(sc->codec_ul),16); memcpy(labels+16,label(sc->container_ul),16);
    memcpy(labels+32,label(sc->picture_descriptor_key),16);
    /* Digest just the media outputs, then print the individual scalar state for diagnosis. */
    struct AVMD5 *md=av_md5_alloc(); av_md5_init(md); av_md5_update(md,labels,sizeof(labels));
    av_md5_update(md,(uint8_t *)&sc->j2k_info,sizeof(sc->j2k_info)); av_md5_final(md,digest); av_free(md);
    for(int k=0;k<16;k++) snprintf(hex+2*k,3,"%02x",digest[k]);
    printf("%d/%d %d %s %d %d/%d %d %d %u %u %d %d %d %d %d %d %d %d %d %d\n",
        kind,i,rc,hex,sc->cid,sc->aspect_ratio.num,sc->aspect_ratio.den,sc->frame_size,sc->micro_version,
        e->flags,e->temporal_ref,sc->interlaced,sc->field_dominance,sc->closed_gop,sc->seq_closed_gop,
        sc->temporal_reordering,sc->sub_descriptor,sc->low_delay,m->cbr_index,p->profile,p->level);
}
int main(int argc,char **argv)
{
    AVFormatContext *s=avformat_alloc_context(); data=av_mallocz(600000+AV_INPUT_BUFFER_PADDING_SIZE);
    av_log_set_level(AV_LOG_QUIET);
    for (int kind=0;kind<7;kind++) for (int i=0;i<512;i++) {
        MXFContext m={0}; MXFStreamContext sc={0}; AVCodecParameters p={0}; AVStream st={0}; AVPacket pkt={0};
        MXFIndexEntry e={.flags=i&0x81,.temporal_ref=(i*3)&1023}; int rc=0;
        s->priv_data=&m; s->oformat=(i&4)?&ff_mxf_d10_muxer.p:&ff_mxf_muxer.p;
        st.priv_data=&sc; st.codecpar=&p; pkt.data=data; pkt.size=128;
        m.header_written=(i%13)==0; sc.aspect_ratio=(AVRational){7,3}; sc.cid=9; sc.micro_version=15;
        sc.field_dominance=5; sc.interlaced=(i>>2)&1; sc.seq_closed_gop=(i%3)-1; sc.closed_gop=i&1;
        sc.codec_ul=&mxf_cdci_descriptor_key; sc.container_ul=&mxf_wav_descriptor_key; sc.picture_descriptor_key=&mxf_cdci_descriptor_key;
        p.width=1920+(i&15); p.height=1080; p.profile=(i%2)?4:0; p.level=(i%7); p.field_order=i%6;
        p.format=(i&1)?AV_PIX_FMT_RGB24:AV_PIX_FMT_GRAY8; p.sample_aspect_ratio=(AVRational){i&15,17};
        memset(&sc.j2k_info,0xa5,sizeof(sc.j2k_info));
        for (int k=0;k<200;k++) data[k]=next()>>24;
        switch (kind) {
        case 0:
            p.profile=(i%12)-3;
            rc=mxf_parse_prores_frame(s,&st,&pkt); break;
        case 1:
            pkt.size=(i%4)+42; AV_WB32(data+40,(i&2)?1228+(i%51):mxf_dnxhd_codec_uls[i%FF_ARRAY_ELEMS(mxf_dnxhd_codec_uls)].cid);
            rc=mxf_parse_dnxhd_frame(s,&st,&pkt); break;
        case 2:
            pkt.size=i%5?120000+i:119999;
            data[4]=i&7; data[451]=(i%32)|(((i>>5)&1)<<5); data[455]=(i>>3)&7; data[456]=i&16;
            rc=mxf_parse_dv_frame(s,&st,&pkt); break;
        case 3: {
            const unsigned types[]={0xb3,0xb5,0xb8,0x00,0x00,0xb5};
            int shift=i%10,sz=shift;
            for (int k=0;k<6;k++) {
                if (i&1 && k==(i%6)) continue;
                AV_WB32(data+sz,0x100|types[k]); sz+=4;
                if (k==0) data[sz+3]=((i%6)<<4);
                if (k==1) { data[sz]=0x10|(i%6); data[sz+1]=(i%10)<<4; }
                if (k==2) data[sz+3]=i&64;
                if (k==3 || k==4) data[sz+1]=((i+k)%7)<<3;
                if (k==5) { data[sz]=0x80; data[sz+3]=i&128; data[sz+4]=(i&32)?128:0; }
                sz+=6;
            }
            pkt.size=i%7?sz:i%(sz+1); rc=mxf_parse_mpeg2_frame(s,&st,&pkt,&e); break;
        }
        case 4: {
            int off=(i>>3)%7, n=0, components=av_pix_fmt_desc_get(p.format)->nb_components;
            memset(data,0xee,off); AV_WB16(data+off,(i%11)?0xff4f:0xff00); AV_WB16(data+off+2,(i%7)?0xff51:0xff90);
            n=off+40; AV_WB16(data+n,(i%5)?components:4);
            pkt.size=i%3?n+2+3*components:i%(n+1);
            rc=mxf_parse_jpeg2000_frame(s,&st,&pkt); break;
        }
        case 5: {
            int config=i&1, v=config?2+(i%5):(i%2);
            if (!config) v=(i>>1)&1;
            unsigned micro=(1u<<(i%29))+(i&15);
            if (argc>1) { v=config?0:3; m.header_written=0; }
            if (config) { p.extradata=extra; p.extradata_size=ffv1_record(extra,1,v,micro); }
            else pkt.size=ffv1_record(data,0,v,micro);
            rc=mxf_parse_ffv1_frame(s,&st,&pkt); break;
        }
        case 6: {
            static const int profiles[]={66,77,88,100,110,122,244,44,9};
            int off=0;
            if (i%3) {
                AV_WB32(data+off,0x167); off+=4;
                off+=sps(data+off,profiles[i%FF_ARRAY_ELEMS(profiles)],i&1,i&2?1:0,(i%5)?i%18:255);
                AV_WB32(data+off,(i%4)?0x168:0x109); off+=4; data[off++]=128;
            }
            AV_WB32(data+off,(i%5)?0x141:0x165); off+=4;
            PutBitContext pb; init_put_bits(&pb,data+off,64); ue(&pb,i%25); ue(&pb,i%42); put_bits(&pb,1,1); flush_put_bits(&pb); off+=put_bytes_output(&pb);
            if ((i%7)==0) pkt.size=i%(off+1);
            else if ((i%4)==0) {
                int size=mxf_h264_codec_uls[i%FF_ARRAY_ELEMS(mxf_h264_codec_uls)].frame_size;
                pkt.size=size>512?size-(i%3?0:512):off;
                memset(data+off,0,pkt.size-off+AV_INPUT_BUFFER_PADDING_SIZE);
            } else pkt.size=off;
            rc=mxf_parse_h264_frame(s,&st,&pkt,&e); break;
        }}
        report(kind,i,rc,&m,&sc,&p,&e);
    }
    s->priv_data=NULL; avformat_free_context(s); av_free(data); return 0;
}
