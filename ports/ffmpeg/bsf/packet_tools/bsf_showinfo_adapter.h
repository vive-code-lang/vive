/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_tools.h>

typedef struct {
    AVBSFContext *ctx;
    AVPacket *pkt;
} ShowPacket;

bool ff_vive_show_packet(uint64_t ref, uint64_t index, uint64_t checksum)
{
    ShowPacket *job = (ShowPacket *)(uintptr_t)ref;
    const AVPacket *pkt = job->pkt;
    AVRational *tb = &job->ctx->time_base_in;
    av_log(job->ctx, AV_LOG_INFO, "n:%7"PRIu64" size:%7d pts:%s pt:%s dts:%s dt:%s "
           "ds:%"PRId64" d:%s adler32:0x%08"PRIx32"\n", index, pkt->size,
           av_ts2str(pkt->pts), av_ts2timestr(pkt->pts, tb),
           av_ts2str(pkt->dts), av_ts2timestr(pkt->dts, tb),
           pkt->duration, av_ts2timestr(pkt->duration, tb), (uint32_t)checksum);
    return true;
}

static int showinfo_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    ShowinfoContext *s = ctx->priv_data;
    ShowPacket job = { ctx, pkt };
    int ret = ff_bsf_get_packet_ref(ctx, pkt);
    if (ret < 0)
        return ret;
    return vive_bsf_showinfo((uintptr_t)&job, pkt->data, pkt->size, s->nb_packets,
                             &s->nb_packets) ? 0 : AVERROR_BUG;
}
