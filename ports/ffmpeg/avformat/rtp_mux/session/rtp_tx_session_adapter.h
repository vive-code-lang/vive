/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_mux.h>

static inline AVFormatContext *tx_format(uint64_t job) { return (void *)(uintptr_t)job; }
static inline RTPMuxContext *tx_context(uint64_t job) { return tx_format(job)->priv_data; }
bool ff_vive_th_streams(uint64_t job, uint64_t *count)
{
    *count = tx_format(job)->nb_streams;
    return true;
}
bool ff_vive_th_stream(uint64_t job, uint64_t *codec, uint64_t *audio, uint64_t *channels,
                       uint64_t *rate, uint64_t *align, uint64_t *width, uint64_t *height,
                       uint64_t *strict, uint64_t *id)
{
    AVFormatContext *f = tx_format(job);
    AVStream *st = f->streams[0];
    AVCodecParameters *p = st->codecpar;
    *codec = p->codec_id; *audio = p->codec_type == AVMEDIA_TYPE_AUDIO;
    *channels = (uint32_t)p->ch_layout.nb_channels; *rate = (uint32_t)p->sample_rate;
    *align = (uint32_t)p->block_align; *width = (uint32_t)p->width; *height = (uint32_t)p->height;
    *strict = (uint32_t)f->strict_std_compliance; *id = (uint32_t)st->id;
    return true;
}
bool ff_vive_th_settings(uint64_t job, uint64_t *payload, uint64_t *ssrc, uint64_t *seq,
                         uint64_t *exact, uint64_t *realtime, uint64_t *size, uint64_t *io)
{
    AVFormatContext *f = tx_format(job);
    RTPMuxContext *s = f->priv_data;
    *payload = (uint32_t)s->payload_type; *ssrc = s->ssrc; *seq = (uint32_t)s->seq;
    *exact = !!(f->flags & AVFMT_FLAG_BITEXACT); *realtime = f->start_time_realtime;
    *size = f->packet_size; *io = (uint32_t)f->pb->max_packet_size;
    return true;
}
bool ff_vive_th_payload_for(uint64_t job, uint64_t *value)
{
    AVFormatContext *f = tx_format(job);
    *value = (uint32_t)ff_rtp_get_payload_type(f, f->streams[0]->codecpar, -1);
    return true;
}
bool ff_vive_th_choose(uint64_t job, uint64_t value)
{
    tx_format(job)->streams[0]->id = tx_context(job)->payload_type = (int32_t)value;
    return true;
}
bool ff_vive_th_random(uint64_t *value) { *value = av_get_random_seed(); return true; }
bool ff_vive_tx_now(uint64_t *value) { *value = ff_ntp_time(); return true; }
bool ff_vive_th_seed(uint64_t job, uint64_t base, uint64_t ssrc, uint64_t first, uint64_t seq)
{
    RTPMuxContext *s = tx_context(job);
    s->timestamp = s->base_timestamp = base;
    s->cur_timestamp = 0;
    s->ssrc = ssrc;
    s->first_rtcp_ntp_time = first;
    s->first_packet = 1;
    s->seq = seq;
    return true;
}
bool ff_vive_th_size(uint64_t job, uint64_t size) { tx_format(job)->packet_size = size; return true; }
bool ff_vive_th_alloc(uint64_t job, uint64_t size, uint64_t *status)
{
    RTPMuxContext *s = tx_context(job);
    s->buf = av_malloc(size);
    *status = s->buf ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_th_free(uint64_t job) { av_freep(&tx_context(job)->buf); return true; }
bool ff_vive_th_payload_size(uint64_t job, uint64_t size) { tx_context(job)->max_payload_size = size; return true; }
bool ff_vive_th_cursor(uint64_t job, uint64_t size)
{
    RTPMuxContext *s = tx_context(job);
    s->buf_ptr = s->buf + size;
    return true;
}
bool ff_vive_th_timebase(uint64_t job, uint64_t rate)
{
    avpriv_set_pts_info(tx_format(job)->streams[0], 32, 1, (uint32_t)rate);
    return true;
}
bool ff_vive_th_frames(uint64_t job, uint64_t value) { tx_context(job)->max_frames_per_packet = value; return true; }
bool ff_vive_th_extra_size(uint64_t job, uint64_t *value)
{
    *value = tx_format(job)->streams[0]->codecpar->extradata_size;
    return true;
}
bool ff_vive_th_extra(uint64_t job, uint64_t at, uint64_t *value)
{
    *value = tx_format(job)->streams[0]->codecpar->extradata[at];
    return true;
}
bool ff_vive_th_length(uint64_t job, uint64_t width) { tx_context(job)->nal_length_size = width; return true; }

static int rtp_write_header(AVFormatContext *f)
{
    uint64_t result;
    return vive_rtp_mux_header((uintptr_t)f, &result) ? (int32_t)result : AVERROR_BUG;
}

typedef struct FFViveTxWire { AVFormatContext *f; const uint8_t *bytes; } FFViveTxWire;
static inline FFViveTxWire *tx_wire(uint64_t job) { return (void *)(uintptr_t)job; }

bool ff_vive_tw_fields(uint64_t job, uint64_t *payload, uint64_t *seq, uint64_t *stamp, uint64_t *ssrc,
                       uint64_t *packets, uint64_t *octets)
{
    RTPMuxContext *s = tx_wire(job)->f->priv_data;
    *payload = (uint32_t)s->payload_type; *seq = (uint32_t)s->seq; *stamp = s->timestamp;
    *ssrc = s->ssrc; *packets = s->packet_count; *octets = s->octet_count;
    return true;
}
bool ff_vive_tw_clock(uint64_t job, uint64_t *first, uint64_t *base, uint64_t *num, uint64_t *den)
{
    AVFormatContext *f = tx_wire(job)->f;
    RTPMuxContext *s = f->priv_data;
    *first = s->first_rtcp_ntp_time; *base = s->base_timestamp;
    *num = (uint32_t)f->streams[0]->time_base.num; *den = (uint32_t)f->streams[0]->time_base.den;
    return true;
}
bool ff_vive_tw_report_at(uint64_t job, uint64_t time)
{
    AVFormatContext *f = tx_wire(job)->f;
    RTPMuxContext *s = f->priv_data;
    av_log(f,AV_LOG_TRACE,"RTCP: %02x %"PRIx64" %"PRIx32"\n",s->payload_type,time,s->timestamp);
    s->last_rtcp_ntp_time = time;
    return true;
}
bool ff_vive_tw_sent(uint64_t job, uint64_t seq, uint64_t packets, uint64_t octets)
{
    RTPMuxContext *s = tx_wire(job)->f->priv_data;
    s->seq = seq; s->packet_count = packets; s->octet_count = octets;
    return true;
}
bool ff_vive_tw_name(uint64_t job, uint64_t *present, uint64_t *size)
{
    RTPMuxContext *s = tx_wire(job)->f->priv_data;
    *present = s->cname != NULL;
    *size = s->cname ? strlen(s->cname) : 0;
    return true;
}
bool ff_vive_tw_name_bytes(uint64_t job, uint64_t size)
{
    AVFormatContext *f = tx_wire(job)->f;
    RTPMuxContext *s = f->priv_data;
    avio_write(f->pb,(const uint8_t *)s->cname,size);
    return true;
}
bool ff_vive_tw_data(uint64_t job, uint64_t size)
{
    FFViveTxWire *j = tx_wire(job);
    avio_write(j->f->pb,j->bytes,(int32_t)size);
    return true;
}
bool ff_vive_tw_w8(uint64_t job, uint64_t value) { avio_w8(tx_wire(job)->f->pb,value); return true; }
bool ff_vive_tw_w16(uint64_t job, uint64_t value) { avio_wb16(tx_wire(job)->f->pb,value); return true; }
bool ff_vive_tw_w32(uint64_t job, uint64_t value) { avio_wb32(tx_wire(job)->f->pb,value); return true; }
bool ff_vive_tw_flush(uint64_t job) { avio_flush(tx_wire(job)->f->pb); return true; }
bool ff_vive_tw_trace_data(uint64_t job, uint64_t size)
{
    av_log(tx_wire(job)->f, AV_LOG_TRACE, "rtp_send_data size=%d\n", (int32_t)size);
    return true;
}

static void vive_tx_sr(AVFormatContext *f, int64_t ntp, int bye)
{
    FFViveTxWire j = {f, NULL};
    vive_rtp_mux_sender_report((uintptr_t)&j,ntp,bye);
}
static void vive_tx_data(AVFormatContext *f, const uint8_t *data, int size, int marker)
{
    FFViveTxWire j = {f, data};
    vive_rtp_mux_datagram((uintptr_t)&j,(uint32_t)size,marker);
}
bool ff_vive_tw_trailer(uint64_t job, uint64_t *output, uint64_t *flags)
{
    *output = tx_format(job)->pb != NULL; *flags = tx_context(job)->flags; return true;
}
bool ff_vive_tw_bye(uint64_t job, uint64_t time) { vive_tx_sr(tx_format(job),time,1); return true; }
static int rtp_write_trailer(AVFormatContext *f)
{
    return vive_rtp_mux_trailer((uintptr_t)f) ? 0 : AVERROR_BUG;
}
static void rtp_deinit(AVFormatContext *f) { ff_vive_th_free((uintptr_t)f); }

bool ff_vive_th_error(uint64_t job, uint64_t event, uint64_t *status)
{
    AVFormatContext *f = tx_format(job);
    RTPMuxContext *s = f->priv_data;
    *status = (uint32_t)AVERROR(EINVAL);
    switch (event) {
    case 1:
        av_log(f, AV_LOG_ERROR, "Only one stream supported in the RTP muxer\n");
        break;
    case 2:
        av_log(f, AV_LOG_ERROR, "Unsupported codec %s\n", avcodec_get_name(f->streams[0]->codecpar->codec_id));
        *status = (uint32_t)-1;
        break;
    case 3:
        av_log(f, AV_LOG_ERROR, "Max packet size %u too low\n", f->packet_size);
        *status = (uint32_t)AVERROR(EIO);
        break;
    case 4:
        av_log(f, AV_LOG_ERROR, "RTP payload size %u too small for MPEG-TS (minimum %d bytes required)\n",
               s->max_payload_size, TS_PACKET_SIZE);
        break;
    case 5:
        switch (f->streams[0]->codecpar->codec_id) {
        case AV_CODEC_ID_DIRAC:
            av_log(s,AV_LOG_ERROR,"Packetizing VC-2 is experimental and does not use all values "
                   "of the specification (even though most receivers may handle it just fine). "
                   "Please set -strict experimental in order to enable it.\n");
            break;
        case AV_CODEC_ID_H261:
            av_log(s,AV_LOG_ERROR,"Packetizing H.261 is experimental and produces incorrect "
                   "packetization for cases where GOBs don't fit into packets "
                   "(even though most receivers may handle it just fine). "
                   "Please set -f_strict experimental in order to enable it.\n");
            break;
        default:
            av_log(s,AV_LOG_ERROR,"Packetizing %s is experimental and its specification is "
                   "still in draft state. Please set -strict experimental in order to enable it.\n",
                   f->streams[0]->codecpar->codec_id == AV_CODEC_ID_VP9 ? "VP9" : "AV1");
        }
        *status = (uint32_t)AVERROR_EXPERIMENTAL;
        break;
    case 6: av_log(f,AV_LOG_ERROR,"dimensions not set\n"); break;
    case 7: av_log(f,AV_LOG_ERROR,"Multistream opus not supported in RTP\n"); break;
    case 8: av_log(f,AV_LOG_ERROR,"Incorrect iLBC block size specified\n"); break;
    case 9: av_log(f,AV_LOG_ERROR,"RTP max payload size too small for AMR\n"); break;
    case 10: av_log(f,AV_LOG_ERROR,"Only mono is supported\n"); break;
    }
    return true;
}
