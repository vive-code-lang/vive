/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_demux.h>

typedef struct FFViveEvcDemux {
    AVFormatContext *fmt;
    AVPacket *pkt;
    const AVBitStreamFilter *filter;
    AVStream *stream;
    uint8_t prefix[EVC_NALU_LENGTH_PREFIX_SIZE];
} FFViveEvcDemux;

static FFViveEvcDemux *evc_demux(uint64_t job)
{
    return (FFViveEvcDemux *)(uintptr_t)job;
}

static EVCDemuxContext *evc_demux_private(uint64_t job)
{
    return evc_demux(job)->fmt->priv_data;
}

bool ff_vive_evcdemux_find(uint64_t job, uint64_t *status)
{
    FFViveEvcDemux *p = evc_demux(job);
    p->filter = av_bsf_get_by_name("evc_frame_merge");
    *status = p->filter ? 0 : (uint32_t)AVERROR_BUG;
    return true;
}
bool ff_vive_evcdemux_stream(uint64_t job, uint64_t *status)
{
    FFViveEvcDemux *p = evc_demux(job);
    p->stream = avformat_new_stream(p->fmt, NULL);
    *status = p->stream ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_evcdemux_parameters(uint64_t job, uint64_t pts_bits, uint64_t num, uint64_t den)
{
    AVStream *st = evc_demux(job)->stream;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_EVC;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    st->avg_frame_rate = evc_demux_private(job)->framerate;
    avpriv_set_pts_info(st, pts_bits, num, den);
    return true;
}

#define FF_VIVE_EVCD_STATUS(name, call) \
    bool ff_vive_evcdemux_##name(uint64_t job, uint64_t *status) \
    { *status = (uint32_t)(call); return true; }
FF_VIVE_EVCD_STATUS(alloc, av_bsf_alloc(evc_demux(job)->filter, &evc_demux_private(job)->bsf))
FF_VIVE_EVCD_STATUS(copy, avcodec_parameters_copy(evc_demux_private(job)->bsf->par_in, evc_demux(job)->stream->codecpar))
FF_VIVE_EVCD_STATUS(init, av_bsf_init(evc_demux_private(job)->bsf))
FF_VIVE_EVCD_STATUS(eof, avio_feof(evc_demux(job)->fmt->pb))
FF_VIVE_EVCD_STATUS(send, av_bsf_send_packet(evc_demux_private(job)->bsf, evc_demux(job)->pkt))
#undef FF_VIVE_EVCD_STATUS

bool ff_vive_evcdemux_seekback(uint64_t job, uint64_t n, uint64_t *status)
{
    *status = (uint32_t)ffio_ensure_seekback(evc_demux(job)->fmt->pb, n);
    return true;
}
bool ff_vive_evcdemux_prefix(uint64_t job, uint64_t n, uint64_t *status)
{
    FFViveEvcDemux *p = evc_demux(job);
    *status = (uint32_t)avio_read(p->fmt->pb, p->prefix, n);
    return true;
}
bool ff_vive_evcdemux_rewind(uint64_t job, uint64_t n)
{
    avio_seek(evc_demux(job)->fmt->pb, -(int64_t)n, SEEK_CUR);
    return true;
}
bool ff_vive_evcdemux_nal(uint64_t job, uint64_t n, uint64_t *status)
{
    FFViveEvcDemux *p = evc_demux(job);
    *status = (uint32_t)av_get_packet(p->fmt->pb, p->pkt, n);
    return true;
}
bool ff_vive_evcdemux_receive(uint64_t job, uint64_t *status, uint64_t *again, uint64_t *eof)
{
    int got = av_bsf_receive_packet(evc_demux_private(job)->bsf, evc_demux(job)->pkt);
    *status = (uint32_t)got;
    *again = got == AVERROR(EAGAIN);
    *eof = got == AVERROR_EOF;
    return true;
}
bool ff_vive_evcdemux_log(uint64_t job, uint64_t sending)
{
    av_log(evc_demux(job)->fmt, AV_LOG_ERROR, "%s", sending
          ? "Failed to send packet to evc_frame_merge filter\n"
          : "evc_frame_merge filter failed to send output packet\n");
    return true;
}
bool ff_vive_evcdemux_free(uint64_t job)
{
    av_bsf_free(&evc_demux_private(job)->bsf);
    return true;
}

static int annexb_probe(const AVProbeData *p)
{
    uint64_t matched;
    return vive_evc_demux_probe(p->buf, p->buf_size, &matched) && matched
         ? AVPROBE_SCORE_EXTENSION + 1 : 0;
}
static int evc_read_header(AVFormatContext *s)
{
    FFViveEvcDemux p = { .fmt = s };
    uint64_t status;
    return vive_evc_demux_header((uintptr_t)&p, &status) ? (int32_t)status : AVERROR_BUG;
}
static int evc_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    FFViveEvcDemux p = { .fmt = s, .pkt = pkt };
    uint64_t status;
    return vive_evc_demux_packet((uintptr_t)&p, p.prefix, sizeof(p.prefix), &status)
         ? (int32_t)status : AVERROR_BUG;
}
static int evc_read_close(AVFormatContext *s)
{
    FFViveEvcDemux p = { .fmt = s };
    uint64_t status;
    return vive_evc_demux_close((uintptr_t)&p, &status) ? (int32_t)status : AVERROR_BUG;
}
