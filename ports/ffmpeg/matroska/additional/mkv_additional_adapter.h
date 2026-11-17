/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mkv_additional.h>

typedef struct FFViveMkvAdditional {
    MatroskaDemuxContext *demux;
    MatroskaTrack *track;
    AVPacket *pkt;
    const uint8_t *data;
    AVDynamicHDRPlus *hdr;
    size_t hdr_size;
} FFViveMkvAdditional;

static FFViveMkvAdditional *mka(uint64_t h)
{
    return (FFViveMkvAdditional *)(uintptr_t)h;
}

bool ff_vive_mka_high_id(uint64_t h, uint64_t id, uint64_t max, uint64_t strict)
{
    FFViveMkvAdditional *j = mka(h);
    av_log(j->demux->ctx, strict ? AV_LOG_ERROR : AV_LOG_WARNING,
           "BlockAddID %"PRIu64" is higher than the reported MaxBlockAdditionID %"PRIu64" "
           "for Track with TrackNumber %"PRIu64"\n", id, max, j->track->num);
    return true;
}

bool ff_vive_mka_missing(uint64_t h, uint64_t id)
{
    av_log(mka(h)->demux->ctx, AV_LOG_WARNING, "BlockAddID %"PRIu64" has no mapping. Skipping\n", id);
    return true;
}

bool ff_vive_mka_entry(uint64_t h, uint64_t i, uint64_t *key, uint64_t *type)
{
    MatroskaBlockAdditionMapping *entries = mka(h)->track->block_addition_mappings.elem;
    *key = entries[i].value;
    *type = entries[i].type;
    return true;
}

bool ff_vive_mka_hdr_alloc(uint64_t h)
{
    FFViveMkvAdditional *j = mka(h);
    j->hdr = av_dynamic_hdr_plus_alloc(&j->hdr_size);
    return j->hdr != NULL;
}

bool ff_vive_mka_hdr_parse(uint64_t h, uint64_t start, uint64_t size, uint64_t *status)
{
    FFViveMkvAdditional *j = mka(h);
    *status = av_dynamic_hdr_plus_from_t35(j->hdr, j->data + start, size);
    return true;
}

bool ff_vive_mka_hdr_publish(uint64_t h, uint64_t *status)
{
    FFViveMkvAdditional *j = mka(h);
    *status = av_packet_add_side_data(j->pkt, AV_PKT_DATA_DYNAMIC_HDR10_PLUS, (uint8_t *)j->hdr, j->hdr_size);
    return true;
}

bool ff_vive_mka_hdr_free(uint64_t h)
{
    av_free(mka(h)->hdr);
    return true;
}

bool ff_vive_mka_publish_bytes(uint64_t h, uint64_t kind, uint64_t start, uint64_t header,
                               uint64_t id, uint64_t size)
{
    FFViveMkvAdditional *j = mka(h);
    enum AVPacketSideDataType tag = kind ? AV_PKT_DATA_LCEVC : AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL;
    uint8_t *out = av_packet_new_side_data(j->pkt, tag, header + size);
    if (!out)
        return false;
    return vive_mka_pack(j->data + start, size, out, header + size, header, id);
}

static int matroska_parse_block_additional(MatroskaDemuxContext *demux, MatroskaTrack *track, AVPacket *pkt,
                                           const uint8_t *data, int size, uint64_t id)
{
    FFViveMkvAdditional j = { .demux = demux, .track = track, .pkt = pkt, .data = data };
    uint64_t status;
    if (!vive_mka_handle(data, size, (uintptr_t)&j, id, demux->is_webm, track->max_block_additional_id,
                         demux->ctx->strict_std_compliance >= FF_COMPLIANCE_STRICT,
                         track->block_addition_mappings.nb_elem, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
