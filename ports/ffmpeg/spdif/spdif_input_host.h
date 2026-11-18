/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "native.h"

bool ff_vive_iec_byte(uint64_t io, uint64_t *value)
{
    *value = avio_r8(iec_io(io));
    return true;
}

bool ff_vive_iec_u16(uint64_t io, uint64_t *value)
{
    *value = avio_rl16(iec_io(io));
    return true;
}

bool ff_vive_iec_eof(uint64_t io, uint64_t *end)
{
    *end = avio_feof(iec_io(io));
    return true;
}

bool ff_vive_iec_tell(uint64_t io, uint64_t *at)
{
    *at = avio_tell(iec_io(io));
    return true;
}

bool ff_vive_iec_packet_new(uint64_t packet, uint64_t size, uint64_t *status)
{
    *status = av_new_packet(iec_packet(packet), size);
    return true;
}

bool ff_vive_iec_packet_pos(uint64_t packet, uint64_t offset)
{
    iec_packet(packet)->pos = offset;
    return true;
}

bool ff_vive_iec_packet_read(uint64_t io, uint64_t packet, uint64_t *amount, uint64_t *size)
{
    AVPacket *p = iec_packet(packet);
    *amount = avio_read(iec_io(io), p->data, p->size);
    *size = p->size;
    return true;
}

bool ff_vive_iec_packet_swap(uint64_t packet)
{
    AVPacket *p = iec_packet(packet);
    ff_spdif_bswap_buf16((uint16_t *)p->data, (const uint16_t *)p->data, p->size >> 1);
    return true;
}

bool ff_vive_iec_skip(uint64_t io, uint64_t amount)
{
    avio_skip(iec_io(io), amount);
    return true;
}

bool ff_vive_iec_streams(uint64_t format, uint64_t wanted, uint64_t *count, uint64_t *matches)
{
    AVFormatContext *s = iec_format(format);
    *count = s->nb_streams;
    *matches = s->nb_streams && s->streams[0]->codecpar->codec_id == spdif_codec_ids[wanted];
    return true;
}

bool ff_vive_iec_new_stream(uint64_t format, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(iec_format(format), NULL);
    return true;
}

bool ff_vive_iec_stream_format(uint64_t stream, uint64_t codec, uint64_t full)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = spdif_codec_ids[codec];
    ffstream(st)->need_parsing = full ? AVSTREAM_PARSE_FULL : AVSTREAM_PARSE_HEADERS;
    return true;
}

bool ff_vive_iec_rates(uint64_t format, uint64_t *bitrate, uint64_t *sample_rate)
{
    AVFormatContext *s = iec_format(format);
    *bitrate = s->bit_rate;
    *sample_rate = s->streams[0]->codecpar->sample_rate;
    return true;
}

bool ff_vive_iec_bitrate(uint64_t format, uint64_t bitrate)
{
    iec_format(format)->bit_rate = bitrate;
    return true;
}

bool ff_vive_iec_packet_shape(uint64_t packet, uint64_t type, uint64_t *period, uint64_t *codec, uint64_t *problem)
{
    const AVPacket *p = iec_packet(packet);
    return vive_spdif_wire_shape(p->data, FFMAX(p->size, AV_AAC_ADTS_HEADER_SIZE),
                                 0, type, period, codec, problem);
}

bool ff_vive_iec_input_warning(uint64_t format, uint64_t reason, uint64_t type, uint64_t *code)
{
    AVFormatContext *s = iec_format(format);
    *code = 0;
    switch (reason) {
    case 1: case 2: case 3:
        av_log(s, AV_LOG_ERROR, "Invalid AAC packet in IEC 61937\n");
        *code = spdif_adts_errors[reason];
        break;
    case 4:
        avpriv_request_sample(s, "Data type 0x%04x in IEC 61937", (unsigned)type);
        *code = AVERROR_PATCHWELCOME;
        break;
    case 5:
        avpriv_request_sample(s, "Packet not ending at a 16-bit boundary");
        break;
    case 6:
        avpriv_report_missing_feature(s, "Codec change in IEC 61937");
        *code = AVERROR_PATCHWELCOME;
        break;
    }
    return true;
}

int ff_spdif_probe(const uint8_t *data, int size, enum AVCodecID *codec)
{
    uint64_t score, kind;
    size_t bytes = FFMAX(size, 0);
    if (!vive_spdif_input_probe(data, bytes ? bytes + 1 : 0, bytes, AVPROBE_SCORE_MAX,
                                AVPROBE_SCORE_EXTENSION, &score, &kind))
        return 0;
    if (kind)
        *codec = spdif_codec_ids[kind];
    return score;
}

static int spdif_probe(const AVProbeData *p)
{
    enum AVCodecID codec;
    return ff_spdif_probe(p->buf, p->buf_size, &codec);
}

static int spdif_read_header(AVFormatContext *s)
{
    uint64_t flags;
    if (!vive_spdif_input_flags(s->ctx_flags, AVFMTCTX_NOHEADER, &flags))
        return AVERROR_INVALIDDATA;
    s->ctx_flags = flags;
    return 0;
}

int ff_spdif_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t rc;
    return vive_spdif_input_packet((uintptr_t)s, (uintptr_t)s->pb, (uintptr_t)pkt,
                                   AVERROR_EOF, AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_INVALIDDATA;
}
