/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after AACBSFContext in pinned libavcodec/bsf/aac_adtstoasc.c. */
#include "bsf_vive.h"

static int vive_adts_packet(AVBSFContext *bsfc, AVPacket *pkt)
{
    AACBSFContext *ctx = bsfc->priv_data;
    uint8_t config[2 + MAX_PCE_SIZE];
    uint64_t skip, side, reason;
    uint8_t *extradata;

    if (!ctx->first_frame_done)
        memset(config, 0, sizeof(config));
    if (!vive_bsf_adts_plan(pkt->data, pkt->size, !!bsfc->par_in->extradata,
                            ctx->first_frame_done, config, sizeof(config),
                            &skip, &side, &reason)) {
        av_log(bsfc, AV_LOG_ERROR, "Truncated program configuration element\n");
        return AVERROR_INVALIDDATA;
    }
    switch (reason) {
    case 1:
        av_log(bsfc, AV_LOG_ERROR, "Input packet too small\n");
        return AVERROR_INVALIDDATA;
    case 2:
        av_log(bsfc, AV_LOG_ERROR, "Error parsing ADTS frame header!\n");
        return AVERROR_INVALIDDATA;
    case 3:
        avpriv_report_missing_feature(bsfc, "Multiple RDBs per frame with CRC");
        return AVERROR_PATCHWELCOME;
    case 4:
        avpriv_report_missing_feature(bsfc, "PCE-based channel configuration "
                                      "without PCE as first syntax element");
        return AVERROR_PATCHWELCOME;
    }
    if (side) {
        extradata = av_packet_new_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, side);
        if (!extradata)
            return AVERROR(ENOMEM);
        memcpy(extradata, config, side);
        ctx->first_frame_done = 1;
    }
    pkt->data += skip;
    pkt->size -= skip;
    return 0;
}
