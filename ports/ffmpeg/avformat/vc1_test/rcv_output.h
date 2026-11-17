/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vc1_test.h"

static inline AVFormatContext *rcv_output(uint64_t ref)
{
    return (AVFormatContext *)(uintptr_t)ref;
}
bool ff_vive_rcv_write(uint64_t job, uint64_t bytes, uint64_t value)
{
    AVIOContext *pb = rcv_output(job)->pb;
    if (bytes == 1) avio_w8(pb, value);
    else if (bytes == 3) avio_wl24(pb, value);
    else avio_wl32(pb, value);
    return true;
}
bool ff_vive_rcv_bytes(uint64_t job, const uint8_t *data, size_t bytes)
{
    avio_write(rcv_output(job)->pb, data, bytes);
    return true;
}
bool ff_vive_rcv_clock(uint64_t job)
{
    avpriv_set_pts_info(rcv_output(job)->streams[0], 32, 1, 1000);
    return true;
}
bool ff_vive_rcv_seek(uint64_t job)
{
    avio_seek(rcv_output(job)->pb, 0, SEEK_SET);
    return true;
}

static int vc1test_write_header(AVFormatContext *s)
{
    AVStream *st = s->streams[0];
    AVCodecParameters *par = st->codecpar;
    size_t available = par->extradata ? (size_t)par->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    return vive_vc1_test_write_header((uintptr_t)s, par->extradata, available, par->height, par->width,
                                      st->avg_frame_rate.num, st->avg_frame_rate.den) ? 0 : AVERROR_INVALIDDATA;
}
static int vc1test_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    RCVContext *ctx = s->priv_data;
    uint64_t count;
    if (!vive_vc1_test_write_packet((uintptr_t)s, pkt->data, pkt->size, pkt->pts,
                                    !!(pkt->flags & AV_PKT_FLAG_KEY), (uint32_t)ctx->frames, &count))
        return AVERROR_INVALIDDATA;
    ctx->frames = (int32_t)count;
    return 0;
}
static int vc1test_write_trailer(AVFormatContext *s)
{
    RCVContext *ctx = s->priv_data;
    return vive_vc1_test_write_trailer((uintptr_t)s, !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL),
                                       (uint32_t)ctx->frames) ? 0 : AVERROR_INVALIDDATA;
}
