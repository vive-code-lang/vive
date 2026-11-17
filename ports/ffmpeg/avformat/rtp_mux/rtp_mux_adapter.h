/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_mux.h>
#include <rtp_tx_session_adapter.h>

typedef struct FFViveTxPacket { AVFormatContext *f; AVPacket *p; } FFViveTxPacket;
static inline FFViveTxPacket *rtx(uint64_t job) { return (void *)(uintptr_t)job; }
static inline RTPMuxContext *rtx_state(uint64_t job) { return rtx(job)->f->priv_data; }

bool ff_vive_tx_state(uint64_t job, uint64_t *first, uint64_t *octets, uint64_t *old, uint64_t *last_time,
                      uint64_t *flags, uint64_t *base, uint64_t *pts, uint64_t *codec, uint64_t *cap,
                      uint64_t *channels, uint64_t *bits, uint64_t *interlaced, uint64_t *key)
{
    FFViveTxPacket *j = rtx(job);
    RTPMuxContext *s = j->f->priv_data;
    AVCodecParameters *p = j->f->streams[0]->codecpar;
    av_log(j->f, AV_LOG_TRACE, "%d: write len=%d\n", j->p->stream_index, j->p->size);
    *first=s->first_packet; *octets=s->octet_count; *old=s->last_octet_count; *last_time=s->last_rtcp_ntp_time;
    *flags=s->flags; *base=s->base_timestamp; *pts=j->p->pts; *codec=p->codec_id; *cap=s->max_payload_size;
    *channels=p->ch_layout.nb_channels; *bits=p->bits_per_coded_sample;
    *interlaced=p->field_order!=AV_FIELD_PROGRESSIVE; *key=!!(j->p->flags & AV_PKT_FLAG_KEY);
    return true;
}
bool ff_vive_tx_report(uint64_t job, uint64_t time) { vive_tx_sr(rtx(job)->f,time,0); return true; }
bool ff_vive_tx_reported(uint64_t job)
{
    RTPMuxContext *s=rtx_state(job);
    s->last_octet_count=s->octet_count;
    s->first_packet=0;
    return true;
}
bool ff_vive_tx_current(uint64_t job, uint64_t stamp) { rtx_state(job)->cur_timestamp=stamp; return true; }
bool ff_vive_tx_stamp(uint64_t job, uint64_t stamp) { rtx_state(job)->timestamp=stamp; return true; }
bool ff_vive_tx_staged(uint64_t job, uint64_t *offset, uint64_t *frames, uint64_t *max, uint64_t *frame)
{
    RTPMuxContext *s=rtx_state(job);
    *offset=s->buf_ptr-s->buf; *frames=s->num_frames; *max=s->max_frames_per_packet;
    *frame=rtx(job)->f->streams[0]->codecpar->block_align;
    return true;
}
bool ff_vive_tx_cursor(uint64_t job, uint64_t offset)
{
    RTPMuxContext *s=rtx_state(job);
    s->buf_ptr=s->buf+offset;
    return true;
}
bool ff_vive_tx_frames(uint64_t job, uint64_t n) { rtx_state(job)->num_frames=n; return true; }
bool ff_vive_tx_buffered(uint64_t job, uint64_t len, uint64_t marker)
{
    ff_rtp_send_data(rtx(job)->f,rtx_state(job)->buf,len,marker);
    return true;
}
bool ff_vive_tx_original(uint64_t job, uint64_t pos, uint64_t len, uint64_t marker)
{
    FFViveTxPacket *j=rtx(job);
    ff_rtp_send_data(j->f,j->p->data+pos,len,marker);
    return true;
}
bool ff_vive_tx_duration(uint64_t job, uint64_t *n)
{
    *n=av_get_audio_frame_duration2(rtx(job)->f->streams[0]->codecpar,0);
    return true;
}
bool ff_vive_tx_expired(uint64_t job, uint64_t *yes)
{
    AVFormatContext *f=rtx(job)->f;
    RTPMuxContext *s=f->priv_data;
    *yes=av_compare_ts(s->cur_timestamp-s->timestamp,f->streams[0]->time_base,f->max_delay,AV_TIME_BASE_Q)>=0;
    return true;
}
bool ff_vive_tx_size_log(uint64_t job, uint64_t size)
{
    av_log(rtx(job)->f,AV_LOG_ERROR,"Packet size %d too large for max RTP payload size %d\n",
           (int32_t)size,rtx_state(job)->max_payload_size);
    return true;
}
bool ff_vive_tx_invalid(uint64_t *status) { *status=(uint32_t)AVERROR(EINVAL); return true; }

bool ff_vive_tx_codec(uint64_t job, uint64_t codec, uint64_t option)
{
    FFViveTxPacket *j=rtx(job);
    AVFormatContext *f=j->f;
    const uint8_t *p=j->p->data;
    int size=j->p->size;
    switch (codec) {
    case AV_CODEC_ID_MPEG1VIDEO: case AV_CODEC_ID_MPEG2VIDEO: ff_rtp_send_mpegvideo(f,p,size); break;
    case AV_CODEC_ID_AAC:
        if (option) ff_rtp_send_latm(f,p,size);
        else ff_rtp_send_aac(f,p,size);
        break;
    case AV_CODEC_ID_AMR_NB: case AV_CODEC_ID_AMR_WB: ff_rtp_send_amr(f,p,size); break;
    case AV_CODEC_ID_AV1: ff_rtp_send_av1(f,p,size,option); break;
    case AV_CODEC_ID_DIRAC: ff_rtp_send_vc2hq(f,p,size,option); break;
    case AV_CODEC_ID_H264: case AV_CODEC_ID_HEVC: ff_rtp_send_h264_hevc(f,p,size); break;
    case AV_CODEC_ID_H261: ff_rtp_send_h261(f,p,size); break;
    case AV_CODEC_ID_H263: case AV_CODEC_ID_H263P:
        if (option) {
            size_t n;
            const uint8_t *info=av_packet_get_side_data(j->p,AV_PKT_DATA_H263_MB_INFO,&n);
            ff_rtp_send_h263_rfc2190(f,p,size,info,n);
        } else ff_rtp_send_h263(f,p,size);
        break;
    case AV_CODEC_ID_VORBIS: case AV_CODEC_ID_THEORA: ff_rtp_send_xiph(f,p,size); break;
    case AV_CODEC_ID_VP8: ff_rtp_send_vp8(f,p,size); break;
    case AV_CODEC_ID_VP9: ff_rtp_send_vp9(f,p,size); break;
    case AV_CODEC_ID_MJPEG: ff_rtp_send_jpeg(f,p,size); break;
    case AV_CODEC_ID_RAWVIDEO: case AV_CODEC_ID_BITPACKED:
        ff_rtp_send_raw_rfc4175(f,p,size,option>>1,option&1);
        break;
    }
    return true;
}

void ff_rtp_send_data(AVFormatContext *f,const uint8_t *data,int length,int marker)
{
    vive_tx_data(f,data,length,marker);
}

static int rtp_write_packet(AVFormatContext *f, AVPacket *p)
{
    FFViveTxPacket j={f,p};
    RTPMuxContext *s=f->priv_data;
    uint64_t status;
    return vive_rtp_mux_write(p->data,p->size,s->buf,f->packet_size,(uintptr_t)&j,&status) ?
           (int32_t)status : AVERROR_BUG;
}
