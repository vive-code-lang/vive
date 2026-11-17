/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the FFmpeg calls made from the three registered callbacks. */
#include "libavutil/mem.h"
#include <stdio.h>
#include <string.h>
static const char *allocation_fault;

static AVStream *cri_trace_new(AVFormatContext *s, const struct AVCodec *codec)
{
    int deny = !strcmp(allocation_fault, "stream");
    AVStream *st;
    if (deny) av_max_alloc(1);
    st = avformat_new_stream(s, codec);
    if (deny) av_max_alloc(INT_MAX);
    printf("new %d\n", !!st);
    return st;
}

static int64_t cri_trace_seek(AVIOContext *pb, int64_t offset, int whence)
{
    int64_t pos = avio_seek(pb, offset, whence);
    printf("seek %"PRId64" %d %"PRId64"\n", offset, whence, pos);
    return pos;
}

static int cri_trace_extra(void *s, AVCodecParameters *par, AVIOContext *pb, int size)
{
    int deny = !strcmp(allocation_fault, "extra");
    int rc;
    if (deny) av_max_alloc(1);
    rc = ff_get_extradata(s, par, pb, size);
    if (deny) av_max_alloc(INT_MAX);
    printf("extra %d %d %d\n", size, rc, par->extradata_size);
    return rc;
}

static int cri_trace_get(AVIOContext *pb, AVPacket *pkt, int size)
{
    int deny = !strcmp(allocation_fault, "packet");
    int rc;
    if (deny) av_max_alloc(1);
    rc = av_get_packet(pb, pkt, size);
    if (deny) av_max_alloc(INT_MAX);
    printf("get %d %d %d %d\n", size, rc, pkt->size, pkt->flags);
    return rc;
}

static int cri_trace_raw(AVFormatContext *s, AVPacket *pkt)
{
    int deny = !strcmp(allocation_fault, "packet");
    int rc;
    if (deny) av_max_alloc(1);
    rc = ff_raw_read_partial_packet(s, pkt);
    if (deny) av_max_alloc(INT_MAX);
    printf("partial %d %d %d\n", rc, pkt->size, pkt->flags);
    return rc;
}

static void cri_trace_trim(AVPacket *pkt, int size)
{
    printf("trim %d %d %d\n", pkt->size, size, pkt->flags);
    av_shrink_packet(pkt, size);
}

#define avformat_new_stream cri_trace_new
#define avio_seek cri_trace_seek
#define ff_get_extradata cri_trace_extra
#define av_get_packet cri_trace_get
#define ff_raw_read_partial_packet cri_trace_raw
#define av_shrink_packet cri_trace_trim
