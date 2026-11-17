/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux_timestamps.h"

bool ffmts_rescale(uint64_t packet, uint64_t value, uint64_t *result)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)packet;
    *result = av_rescale_q((int64_t)value, AV_TIME_BASE_Q, p->time_base);
    return true;
}

static int ffmts_order(Muxer *mux, MuxStream *ms, AVPacket *pkt)
{
    OutputStream *ost = &ms->ost;
    uint64_t pts, dts, guessed, before, action;
    if (!vive_ffmpeg_mux_order(pkt->pts, pkt->dts, ms->last_mux_dts, ost->type,
                               !!(mux->fc->oformat->flags & AVFMT_NOTIMESTAMPS),
                               !!(mux->fc->oformat->flags & AVFMT_TS_NONSTRICT),
                               !!exit_on_error, &pts, &dts, &guessed, &before, &action)) return AVERROR_BUG;
    if (guessed)
        av_log(ost, AV_LOG_WARNING, "Invalid DTS: %"PRId64" PTS: %"PRId64", replacing by guess\n", pkt->dts, pkt->pts);
    pkt->pts = (int64_t)pts;
    pkt->dts = (int64_t)dts;
    if (action) {
        const int level = action == 3 ? AV_LOG_ERROR : action == 2 ? AV_LOG_WARNING : AV_LOG_DEBUG;
        av_log(ost, level, "Non-monotonic DTS; previous: %"PRId64", current: %"PRId64"; ", ms->last_mux_dts, (int64_t)before);
        if (action == 3) return AVERROR(EINVAL);
        av_log(ost, level, "changing to %"PRId64". This may result in incorrect timestamps in the output file.\n", pkt->dts);
    }
    return 0;
}
