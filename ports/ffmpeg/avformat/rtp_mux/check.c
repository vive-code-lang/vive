/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Capture the selected codec callback without asking unrelated codec
 * payload parsers to interpret synthetic bytes. */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define av_get_random_seed tx_fixture_random
#define ff_ntp_time tx_fixture_time
#define ff_rtp_send_mpegvideo tx_fixture_mpegvideo
#define ff_rtp_send_aac tx_fixture_aac
#define ff_rtp_send_latm tx_fixture_latm
#define ff_rtp_send_amr tx_fixture_amr
#define ff_rtp_send_av1 tx_fixture_av1
#define ff_rtp_send_vc2hq tx_fixture_vc2hq
#define ff_rtp_send_h264_hevc tx_fixture_h264_hevc
#define ff_rtp_send_h261 tx_fixture_h261
#define ff_rtp_send_h263 tx_fixture_h263
#define ff_rtp_send_h263_rfc2190 tx_fixture_h263_rfc2190
#define ff_rtp_send_xiph tx_fixture_xiph
#define ff_rtp_send_vp8 tx_fixture_vp8
#define ff_rtp_send_vp9 tx_fixture_vp9
#define ff_rtp_send_jpeg tx_fixture_jpeg
#define ff_rtp_send_raw_rfc4175 tx_fixture_raw_rfc4175
#include "libavformat/rtpenc.c"
#undef av_get_random_seed
#undef ff_ntp_time

static uint32_t random_state, clock_calls;
static int64_t time_now;
uint32_t tx_fixture_random(void) { random_state = 1664525 * random_state + 1013904223; return random_state; }
uint64_t tx_fixture_time(void) { clock_calls++; return time_now++; }

static void data_bytes(const uint8_t *p, int size)
{
    for (int i=0;i<size;i++) printf("%02x",p[i]);
}
static int datagram(void *opaque, const uint8_t *p,int size)
{
    printf("wire %d ",size);
    data_bytes(p,size);
    putchar('\n');
    return size;
}
static void delegated(const char *name,const uint8_t *p,int len,int x,int y)
{
    printf("codec %s %d/%d/%d ",name,x,y,len);
    data_bytes(p,len);
    putchar('\n');
}
#define TX_CODEC(name) \
    void tx_fixture_##name(AVFormatContext *f,const uint8_t *p,int n) { delegated(#name,p,n,0,0); }
TX_CODEC(mpegvideo)
TX_CODEC(aac)
TX_CODEC(latm)
TX_CODEC(amr)
TX_CODEC(h264_hevc)
TX_CODEC(h261)
TX_CODEC(h263)
TX_CODEC(xiph)
TX_CODEC(vp8)
TX_CODEC(vp9)
TX_CODEC(jpeg)
#undef TX_CODEC
void tx_fixture_av1(AVFormatContext *f,const uint8_t *p,int n,int key) { delegated("av1",p,n,key,0); }
void tx_fixture_vc2hq(AVFormatContext *f,const uint8_t *p,int n,int interlaced) { delegated("vc2",p,n,interlaced,0); }
void tx_fixture_raw_rfc4175(AVFormatContext *f,const uint8_t *p,int n,int interlaced,int field)
{ delegated("raw-rfc4175",p,n,interlaced,field); }
void tx_fixture_h263_rfc2190(AVFormatContext *f,const uint8_t *p,int n,const uint8_t *info,int length)
{ delegated("h263-rfc2190",p,n,length,info ? *info : -1); }

static void capture_log(void *ctx,int level,const char *fmt,va_list args)
{
    if (level <= AV_LOG_TRACE) vfprintf(stderr,fmt,args);
}

static const enum AVCodecID codecs[] = {
    AV_CODEC_ID_DIRAC, AV_CODEC_ID_H261, AV_CODEC_ID_H263, AV_CODEC_ID_H263P, AV_CODEC_ID_H264,
    AV_CODEC_ID_HEVC, AV_CODEC_ID_MPEG1VIDEO, AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_MPEG4, AV_CODEC_ID_AAC,
    AV_CODEC_ID_MP2, AV_CODEC_ID_MP3, AV_CODEC_ID_PCM_ALAW, AV_CODEC_ID_PCM_MULAW, AV_CODEC_ID_PCM_S8,
    AV_CODEC_ID_PCM_S16BE, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_PCM_S24BE, AV_CODEC_ID_PCM_U16BE, AV_CODEC_ID_PCM_U16LE,
    AV_CODEC_ID_PCM_U8, AV_CODEC_ID_MPEG2TS, AV_CODEC_ID_AMR_NB, AV_CODEC_ID_AMR_WB, AV_CODEC_ID_VORBIS,
    AV_CODEC_ID_THEORA, AV_CODEC_ID_VP8, AV_CODEC_ID_VP9, AV_CODEC_ID_AV1, AV_CODEC_ID_ADPCM_G722,
    AV_CODEC_ID_ADPCM_G726, AV_CODEC_ID_ADPCM_G726LE, AV_CODEC_ID_ILBC, AV_CODEC_ID_MJPEG, AV_CODEC_ID_SPEEX,
    AV_CODEC_ID_OPUS, AV_CODEC_ID_RAWVIDEO, AV_CODEC_ID_BITPACKED, AV_CODEC_ID_G728,
    AV_CODEC_ID_FLAC,
};
static void record(AVFormatContext *f,int ret)
{
    RTPMuxContext *s=f->priv_data;
    AVStream *st=f->nb_streams ? f->streams[0] : NULL;
    int offset=(s->buf && s->buf_ptr) ? s->buf_ptr-s->buf : -1;
    printf("state %d %d %u %u %u %u %d %d/%d %u/%u/%u %u %d %d %d %d %"PRId64"/%"PRId64" %u/%u %d %u %u ",
           ret,s->payload_type,s->ssrc,s->timestamp,s->base_timestamp,s->cur_timestamp,
           s->seq,st ? st->time_base.num : 0,st ? st->time_base.den : 0,
           s->packet_count,s->octet_count,s->last_octet_count,f->packet_size,
           s->max_payload_size,offset,s->num_frames,s->max_frames_per_packet,
           s->first_rtcp_ntp_time,s->last_rtcp_ntp_time,random_state,clock_calls,
           s->first_packet,s->nal_length_size,s->buf != NULL);
    if (offset>0) data_bytes(s->buf,offset);
    putchar('\n');
}

static int session(enum AVCodecID codec,unsigned seed, int impossible)
{
    static const unsigned sizes[]={12,13,18,64,100,128,200,388,1200};
    AVFormatContext *f=NULL;
    AVIOContext *pb;
    AVStream *st;
    AVPacket *pkt=av_packet_alloc();
    if (!pkt || avformat_alloc_output_context2(&f,NULL,"rtp",NULL)<0)
        return 1;
    pb=avio_alloc_context(av_malloc(2048),2048,1,NULL,NULL,datagram,NULL);
    if (!pb || !(st=avformat_new_stream(f,NULL))) return 1;
    RTPMuxContext *s=f->priv_data;
    f->pb=pb;
    f->flags |= AVFMT_FLAG_CUSTOM_IO;
    if (seed&1) f->flags |= AVFMT_FLAG_BITEXACT;
    pb->max_packet_size=impossible ? 13 : sizes[seed%FF_ARRAY_ELEMS(sizes)];
    f->packet_size= seed%3==2 ? 0 : seed%3==1 ? pb->max_packet_size + 7 : pb->max_packet_size;
    f->max_delay=(seed & 1) ? 10000 : 0;
    f->strict_std_compliance=(seed%3) ? FF_COMPLIANCE_EXPERIMENTAL : FF_COMPLIANCE_NORMAL;
    f->start_time_realtime=seed%4==0 ? 0 : seed%4==1 ? AV_NOPTS_VALUE : seed%4==2 ? 1712345678912LL : -1234567;
    s->flags=(seed & 1 ? FF_RTP_FLAG_SEND_BYE : 0) | (seed & 2 ? FF_RTP_FLAG_SKIP_RTCP : 0) |
             (seed & 4 ? FF_RTP_FLAG_RFC2190|FF_RTP_FLAG_MP4A_LATM : 0);
    s->seq=(seed%3)==0 ? -1 : 65534 + (int)(seed%4);
    s->ssrc=(seed & 1) ? 0 : 0x1234abcd;
    s->payload_type=(seed%3)==0 ? 105 : -1;
    st->id=(seed%3)==1 ? 99 : 42;
    AVCodecParameters *p=st->codecpar;
    p->codec_id=codec;
    p->codec_type=avcodec_get_type(codec);
    p->sample_rate=8000+(seed%3)*8000;
    p->ch_layout.nb_channels=1+seed%3;
    p->bits_per_coded_sample=2+seed%4;
    p->block_align=seed%3==2 ? 33 : seed%3 ? 50 : 38;
    p->width=seed%5==1 ? 0 : 67;
    p->height=seed%5==2 ? -1 : 53;
    p->field_order=seed & 1 ? AV_FIELD_PROGRESSIVE : AV_FIELD_TT;
    p->extradata=av_mallocz(64+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!p->extradata) return 1;
    p->extradata_size=seed%4 ? 28 : 4;
    p->extradata[0]=seed&1;
    p->extradata[4]=p->extradata[21]=seed%4;
    if (seed==17) avformat_new_stream(f,NULL);
    time_now=2208988800000000LL + 12345678;
    random_state=seed;
    clock_calls=0;
    char name[270];
    memset(name,'a'+seed%16,sizeof(name));name[seed%4==0 ? 0 : seed%4==1 ? 1 : seed%4==2 ? 11 : 269]=0;
    if (seed%5) s->cname=av_strdup(name);
    printf("session %u/%u\n",(unsigned)codec,seed);
    if (seed==16) av_max_alloc(1);
    int ret=ff_rtp_muxer.write_header(f);
    av_max_alloc(INT_MAX);
    if (s->buf) memset(s->buf,seed,f->packet_size);
    record(f,ret);
    if (ret>=0) {
        int bits = codec==AV_CODEC_ID_ADPCM_G726||codec==AV_CODEC_ID_ADPCM_G726LE ?
                   p->bits_per_coded_sample*p->ch_layout.nb_channels :
                   (codec==AV_CODEC_ID_PCM_S24BE ? 24 : 16)*p->ch_layout.nb_channels;
        /* A payload smaller than one aligned sample, or an MPEG-audio
         * fragment header with no data byte, cannot advance in stock. */
        int no_progress=(s->max_payload_size<4 && p->codec_type==AVMEDIA_TYPE_AUDIO) ||
                        ((codec==AV_CODEC_ID_MP2||codec==AV_CODEC_ID_MP3) && s->max_payload_size<=4) ||
                        (codec==AV_CODEC_ID_ILBC && s->max_payload_size < p->block_align) ||
                        (p->codec_type==AVMEDIA_TYPE_AUDIO && bits && s->max_payload_size < bits/av_gcd(bits,8));
        s->packet_count=0xfffffffe;s->octet_count=0xfffffff0;s->last_octet_count=0xfffff010;
        for (int i=0; i<(impossible ? 1 : 7) && (!no_progress || impossible); i++) {
            int n=i==0 ? 0 : i==1 ? 5 : i==2 ? s->max_payload_size : i==3 ? s->max_payload_size+1 :
                  i==4 ? 407 : i==5 ? 91 : 602;
            if (impossible) n=12;
            av_packet_unref(pkt);
            if(av_new_packet(pkt,n)<0) return 1;
            for (int j=0;j<n;j++) pkt->data[j]=(seed+j+i)&255;
            pkt->stream_index=0;
            pkt->pts=(i==2 ? -200 : i*3600);
            pkt->flags=i&1 ? AV_PKT_FLAG_KEY : 0;
            if (i&1) {
                uint8_t *sd=av_packet_new_side_data(pkt,AV_PKT_DATA_H263_MB_INFO,3);
                if (!sd) return 1;
                memcpy(sd,"abc",3);
            }
            time_now += i%2 ? 6000000 : 210;
            if (i==5) s->octet_count+=7000;
            printf("write %u/%u/%d\n",(unsigned)codec,seed,i);
            ret=ff_rtp_muxer.write_packet(f,pkt);
            record(f,ret);
            if (impossible && ret != AVERROR(EINVAL)) return 1;
        }
        if (seed%3==1) f->pb=NULL;
        ret=ff_rtp_muxer.write_trailer(f);
        printf("trailer %u/%u\n",(unsigned)codec,seed);
        record(f,ret);
        f->pb=pb;
    }
    ff_rtp_muxer.deinit(f);
    av_packet_free(&pkt);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    f->pb=NULL;
    avformat_free_context(f);
    return 0;
}

int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture_log);
    if (argc==2 && !strcmp(argv[1], "--impossible-payload")) {
        if (session(AV_CODEC_ID_PCM_S24BE,3,1) || session(AV_CODEC_ID_MP3,3,1)) return 1;
        puts("2 impossible payload capacities returned EINVAL");
        return 0;
    }
    for (unsigned i=0;i<FF_ARRAY_ELEMS(codecs);i++)
        for (unsigned seed=0;seed<18;seed++)
            if (session(codecs[i],seed,0)) return 1;
    return ferror(stdout) || ferror(stderr);
}
