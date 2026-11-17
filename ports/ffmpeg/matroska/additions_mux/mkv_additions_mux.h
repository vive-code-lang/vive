/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mkv_additions_mux.h>

typedef struct FFViveMkvAdditions {
    EbmlWriter *writer;
    const AVPacket *pkt;
    const uint8_t *data[3];
    EbmlBinaryParts part[3];
    /* BlockAddID, BlockAdditional header and the longest T.35 prefix. */
    uint8_t prefix[3][3 + 1 + 8 + 6];
    uint8_t hdr[AV_HDR_PLUS_MAX_PAYLOAD_SIZE];
} FFViveMkvAdditions;

bool ff_vive_mkw_hdr_payload(uint64_t job, uint64_t *status, uint64_t *size)
{
    FFViveMkvAdditions *j = (FFViveMkvAdditions *)(uintptr_t)job;
    size_t side_size, payload_size = sizeof(j->hdr);
    uint8_t *out = j->hdr;
    const AVDynamicHDRPlus *hdr = (const AVDynamicHDRPlus *)
        av_packet_get_side_data(j->pkt, AV_PKT_DATA_DYNAMIC_HDR10_PLUS, &side_size);
    *status = 0;
    *size = 0;
    if (hdr && side_size) {
        *status = av_dynamic_hdr_plus_to_t35(hdr, &out, &payload_size);
        *size = payload_size;
    }
    return true;
}

bool ff_vive_mkw_add_more(uint64_t job, uint64_t kind, uint64_t id,
                          uint64_t offset, uint64_t size)
{
    FFViveMkvAdditions *j = (FFViveMkvAdditions *)(uintptr_t)job;
    uint64_t len;
    if (!vive_mkw_prefix(j->prefix[kind], sizeof(j->prefix[kind]), kind, id, size, &len))
        return false;
    EbmlElement *elem = ebml_writer_add(j->writer, MATROSKA_ID_BLOCKMORE, EBML_BIN_PREFIXED);
    elem->size = len + size;
    j->part[kind] = (EbmlBinaryParts){ .prefix = j->prefix[kind], .prefix_size = len,
                                      .body = j->data[kind] + offset };
    elem->priv.parts = &j->part[kind];
    return true;
}

static int mkv_collect_additions(FFViveMkvAdditions *j, mkv_track *track,
                                 const AVCodecParameters *par, int webm)
{
    uint64_t status, maximum;
    size_t opaque_size, lcevc_size = 0;
    j->data[0] = av_packet_get_side_data(j->pkt, AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL, &opaque_size);
    j->data[1] = j->hdr;
    if (!webm && par->codec_id == AV_CODEC_ID_AV1)
        j->data[2] = av_packet_get_side_data(j->pkt, AV_PKT_DATA_LCEVC, &lcevc_size);
    if (!vive_mkw_packet(j->data[0], opaque_size, (uintptr_t)j, par->codec_type == AVMEDIA_TYPE_VIDEO,
                         lcevc_size, &status, &maximum))
        return AVERROR_BUG;
    track->max_blockaddid = FFMAX(track->max_blockaddid, maximum);
    return (int)(int64_t)status;
}
