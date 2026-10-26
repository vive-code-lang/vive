/* The upstream muxer owns its AVIOContext, AVPackets and strided AVFrames.
 * Vive supplies the stream header, marker and exact row geometry. */
#ifndef VIVE_Y4M_MUX_H
#define VIVE_Y4M_MUX_H

#include "y4m_vive.h"

static int vive_y4m_output_profile(const AVCodecParameters *p)
{
    return p->format == AV_PIX_FMT_YUV420P &&
           (p->field_order == AV_FIELD_UNKNOWN || p->field_order == AV_FIELD_PROGRESSIVE) &&
           (p->chroma_location == AVCHROMA_LOC_UNSPECIFIED ||
            p->chroma_location == AVCHROMA_LOC_CENTER || p->chroma_location == AVCHROMA_LOC_LEFT) &&
           (p->color_range == AVCOL_RANGE_UNSPECIFIED || p->color_range == AVCOL_RANGE_MPEG ||
            p->color_range == AVCOL_RANGE_JPEG);
}

static int vive_y4m_mux_header(AVFormatContext *s, const AVStream *st)
{
    const AVCodecParameters *p = st->codecpar;
    uint8_t line[128] = { 0 };
    uint64_t n, final;
    unsigned range = p->color_range == AVCOL_RANGE_JPEG ? 2 : p->color_range == AVCOL_RANGE_MPEG;

    if (!vive_y4m_write_header(line, sizeof(line), p->width, p->height,
                               st->time_base.den, st->time_base.num, st->sample_aspect_ratio.num,
                               st->sample_aspect_ratio.den, p->chroma_location == AVCHROMA_LOC_LEFT, &n) ||
        !n || n > sizeof(line) || line[n - 1] != '\n' ||
        !vive_y4m_range(line, sizeof(line), n, range, &final) ||
        final < n || final > sizeof(line) || line[final - 1] != '\n')
        return AVERROR_INVALIDDATA;
    avio_write(s->pb, line, final);
    return s->pb->error;
}

static int vive_y4m_mux_packet(AVFormatContext *s, const AVStream *st, const AVPacket *pkt)
{
    const AVCodecParameters *p = st->codecpar;
    const AVFrame *frame = (const AVFrame *)pkt->data;
    uint64_t layout[3], n;
    uint8_t marker[6];

    if (p->codec_id == AV_CODEC_ID_RAWVIDEO) {
        if (!vive_y4m_size(p->width, p->height, &n) || n != pkt->size)
            return AVERROR_INVALIDDATA;
    } else {
        if (p->width != frame->width || p->height != frame->height)
            return AVERROR(EINVAL);
        for (unsigned k = 0; k < 3; ++k) {
            if (!vive_y4m_plane(p->width, p->height, k, &layout[k]) ||
                !(uint32_t)layout[k] || !(layout[k] >> 32) ||
                (uint32_t)layout[k] > p->width || (layout[k] >> 32) > p->height)
                return AVERROR_INVALIDDATA;
        }
    }
    if (!vive_y4m_write_frame(marker, sizeof(marker), &n) || n != sizeof(marker))
        return AVERROR_INVALIDDATA;
    avio_write(s->pb, marker, sizeof(marker));
    if (p->codec_id == AV_CODEC_ID_RAWVIDEO) {
        avio_write(s->pb, pkt->data, pkt->size);
    } else {
        for (unsigned k = 0; k < 3; ++k) {
            unsigned rows = layout[k] >> 32, width = (uint32_t)layout[k];
            for (unsigned y = 0; y < rows; ++y)
                avio_write(s->pb, frame->data[k] + (ptrdiff_t)y * frame->linesize[k], width);
        }
    }
    return s->pb->error;
}

#endif
