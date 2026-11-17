/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <extradata_format.h>
#include <vive_extradata.h>

bool ff_vive_ed_log_obu(uint64_t ref, uint64_t kind, uint64_t temporal,
                        uint64_t spatial, uint64_t size)
{
    av_log((AVBSFContext *)(uintptr_t)ref, AV_LOG_DEBUG,
           "obu_type: %d, temporal_id: %d, spatial_id: %d, payload size: %d\n",
           (int)kind, (int)temporal, (int)spatial, (int)size);
    return true;
}

static int remove_extradata(AVBSFContext *ctx, AVPacket *pkt)
{
    RemoveExtradataContext *s = ctx->priv_data;
    uint64_t skip;
    int ret = ff_bsf_get_packet_ref(ctx, pkt);
    if (ret < 0)
        return ret;
    if (!vive_extra_remove((uintptr_t)ctx, pkt->data, pkt->size, extra_family(ctx->par_in->codec_id),
                           s->freq, !!(pkt->flags & AV_PKT_FLAG_KEY), &skip)) {
        av_packet_unref(pkt);
        return AVERROR_INVALIDDATA;
    }
    if (skip) {
        pkt->data += skip;
        pkt->size -= skip;
    }
    return 0;
}
