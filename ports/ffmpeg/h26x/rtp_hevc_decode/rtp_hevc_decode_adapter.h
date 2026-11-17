/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_hevc_decode.h>

typedef struct FFViveHevcRTP {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *pkt;
    PayloadContext *context;
    const uint8_t *data;
    const char *text;
    int size;
} FFViveHevcRTP;

static inline FFViveHevcRTP *rhevc_job(uint64_t ctx)
{
    return (FFViveHevcRTP *)(uintptr_t)ctx;
}

typedef struct FFViveHEVCParameter { uint8_t **data; int *size; } FFViveHEVCParameter;

static inline FFViveHEVCParameter rhevc_set(PayloadContext *p, unsigned int group)
{
    const FFViveHEVCParameter sets[] = {
        { &p->vps, &p->vps_size }, { &p->sps, &p->sps_size },
        { &p->pps, &p->pps_size }, { &p->sei, &p->sei_size }
    };
    return sets[group];
}

bool ff_vive_rhevc_short(uint64_t j, uint64_t *status)
{
    FFViveHevcRTP *s = rhevc_job(j);
    av_log(s->format, AV_LOG_ERROR, "Too short RTP/HEVC packet, got %d bytes\n", s->size);
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rhevc_layer(uint64_t j, uint64_t *status)
{
    avpriv_report_missing_feature(rhevc_job(j)->format, "Multi-layer HEVC coding");
    *status = (uint32_t)AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_rhevc_temporal(uint64_t j, uint64_t *status)
{
    av_log(rhevc_job(j)->format, AV_LOG_ERROR, "Illegal temporal ID in RTP/HEVC packet\n");
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rhevc_type(uint64_t j, uint64_t type, uint64_t *status)
{
    av_log(rhevc_job(j)->format, AV_LOG_ERROR, "Unsupported (HEVC) NAL type (%d)\n", (int)type);
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rhevc_aggregate(uint64_t j, uint64_t pos, uint64_t skip, uint64_t *status)
{
    FFViveHevcRTP *s = rhevc_job(j);
    *status = (uint32_t)ff_h264_handle_aggregated_packet(s->format, s->context, s->pkt, s->data + pos,
                                                       s->size - (int)pos, skip, NULL, 0);
    return true;
}

bool ff_vive_rhevc_fragment(uint64_t j, uint64_t pos, uint64_t start, uint64_t header,
                           uint64_t size, uint64_t *status)
{
    FFViveHevcRTP *s = rhevc_job(j);
    const uint8_t nal[2] = { header >> 8, header };
    *status = (uint32_t)ff_h264_handle_frag_packet(s->pkt, s->data + pos, s->size - (int)pos, start, nal, size);
    return true;
}

bool ff_vive_rhevc_trace_fu(uint64_t j, uint64_t kind, uint64_t length)
{
    av_log(rhevc_job(j)->format, AV_LOG_TRACE, " FU type %d with %d bytes\n", (int)kind, (int32_t)length);
    return true;
}

bool ff_vive_rhevc_short_fu(uint64_t j, uint64_t length, uint64_t *status)
{
    av_log(rhevc_job(j)->format, AV_LOG_ERROR, "Too short RTP/HEVC packet, got %d bytes of NAL unit type %d\n",
           (int32_t)length, 49);
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rhevc_empty_fu(uint64_t *status)
{
    *status = (uint32_t)AVERROR(EAGAIN);
    return true;
}

bool ff_vive_rhevc_flags(uint64_t j, uint64_t *status)
{
    av_log(rhevc_job(j)->format, AV_LOG_ERROR, "Illegal combination of S and E bit in RTP/HEVC packet\n");
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rhevc_paci(uint64_t j, uint64_t *status)
{
    avpriv_report_missing_feature(rhevc_job(j)->format, "PACI packets for RTP/HEVC");
    *status = (uint32_t)AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_rhevc_stream(uint64_t j)
{
    FFViveHevcRTP *s = rhevc_job(j);
    s->pkt->stream_index = s->stream->index;
    return true;
}

static int hevc_handle_packet(AVFormatContext *s, PayloadContext *p, AVStream *stream, AVPacket *pkt,
                              uint32_t *timestamp, const uint8_t *data, int size, uint16_t seq, int flags)
{
    FFViveHevcRTP j = { .format = s, .stream = stream, .pkt = pkt, .context = p, .data = data, .size = size };
    uint64_t status;
    return vive_rtp_hevc_receive(data, FFMAX(0, size), (uintptr_t)&j, p->using_donl_field, &status) ?
           (int32_t)status : AVERROR_BUG;
}

bool ff_vive_rhevc_framesize(uint64_t j, uint64_t at)
{
    FFViveHevcRTP *s = rhevc_job(j);
    ff_h264_parse_framesize(s->stream->codecpar, s->text + at);
    return true;
}

bool ff_vive_rhevc_set(uint64_t j, uint64_t group)
{
    FFViveHevcRTP *s = rhevc_job(j);
    FFViveHEVCParameter set = rhevc_set(s->context, group);
    ff_h264_parse_sprop_parameter_sets(s->format, set.data, set.size, s->text);
    return true;
}

bool ff_vive_rhevc_profile(uint64_t j, uint64_t id)
{
    FFViveHevcRTP *s = rhevc_job(j);
    s->context->profile_id = (int32_t)id;
    av_log(s->format, AV_LOG_TRACE, "SDP: found profile-id: %d\n", s->context->profile_id);
    return true;
}

bool ff_vive_rhevc_enable_don(uint64_t j)
{
    rhevc_job(j)->context->using_donl_field = 1;
    return true;
}

bool ff_vive_rhevc_don(uint64_t j, uint64_t *value)
{
    *value = rhevc_job(j)->context->using_donl_field;
    return true;
}

bool ff_vive_rhevc_trace_don(uint64_t j, uint64_t field, uint64_t state)
{
    av_log(rhevc_job(j)->format, AV_LOG_TRACE, "Found %s in SDP, DON field usage is: %d\n",
           field ? "sprop-depack-buf-nalus" : "sprop-max-don-diff", (int)state);
    return true;
}

static int rhevc_attribute(AVFormatContext *s, AVStream *stream, PayloadContext *p,
                           const char *name, const char *value)
{
    FFViveHevcRTP j = { .format = s, .stream = stream, .context = p, .text = value };
    return vive_rtp_hevc_attribute((const uint8_t *)name, strlen(name), (const uint8_t *)value,
                                   strlen(value), (uintptr_t)&j) ? 0 : AVERROR_BUG;
}

bool ff_vive_rhevc_fmtp(uint64_t j, uint64_t at, uint64_t *status)
{
    FFViveHevcRTP *s = rhevc_job(j);
    *status = (uint32_t)ff_parse_fmtp(s->format, s->stream, s->context, s->text + at, rhevc_attribute);
    return true;
}

bool ff_vive_rhevc_size(uint64_t j, uint64_t group, uint64_t *size)
{
    *size = *rhevc_set(rhevc_job(j)->context, group).size;
    return true;
}

bool ff_vive_rhevc_allocate(uint64_t j, uint64_t size, uint64_t *status)
{
    AVCodecParameters *par = rhevc_job(j)->stream->codecpar;
    par->extradata_size = size;
    *status = (uint32_t)ff_alloc_extradata(par, size);
    return true;
}

bool ff_vive_rhevc_copy(uint64_t j, uint64_t group, uint64_t at, uint64_t size)
{
    FFViveHevcRTP *s = rhevc_job(j);
    FFViveHEVCParameter set = rhevc_set(s->context, group);
    memcpy(s->stream->codecpar->extradata + at, *set.data, size);
    return true;
}

bool ff_vive_rhevc_release(uint64_t j, uint64_t group)
{
    FFViveHEVCParameter set = rhevc_set(rhevc_job(j)->context, group);
    av_freep(set.data);
    *set.size = 0;
    return true;
}

static int hevc_parse_sdp_line(AVFormatContext *s, int stream, PayloadContext *p, const char *line)
{
    FFViveHevcRTP j = { .format = s, .stream = stream >= 0 ? s->streams[stream] : NULL, .context = p, .text = line };
    uint64_t status;
    return vive_rtp_hevc_line((const uint8_t *)line, stream >= 0 ? strlen(line) : 0,
                             (uintptr_t)&j, (uint32_t)stream, &status) ? (int32_t)status : AVERROR_BUG;
}
