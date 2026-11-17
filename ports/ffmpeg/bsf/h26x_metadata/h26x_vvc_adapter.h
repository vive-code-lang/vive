/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_metadata_job.h>

META_BASE(h266)
META_NAL(h266, H266RawNALUnitHeader)

bool ff_meta_h266_slice(uint64_t h, uint64_t i, uint64_t *type)
{
    const H266RawSlice *slice = metadata_job(h)->fragment->units[i].content;
    *type = slice->header.sh_slice_type;
    return true;
}

bool ff_meta_h266_picture(uint64_t h, uint64_t i, uint64_t *irap)
{
    const H266RawPH *ph = metadata_job(h)->fragment->units[i].content;
    *irap = ph->ph_picture_header.ph_gdr_or_irap_pic_flag;
    return true;
}

bool ff_meta_h266_embedded(uint64_t h, uint64_t i, uint64_t *present, uint64_t *irap)
{
    const H266RawSlice *slice = metadata_job(h)->fragment->units[i].content;
    *present = slice->header.sh_picture_header_in_slice_header_flag;
    *irap = slice->header.sh_picture_header.ph_gdr_or_irap_pic_flag;
    return true;
}

bool ff_meta_h266_missing(uint64_t h)
{
    av_log(metadata_job(h)->bsf, AV_LOG_ERROR, "no available picture header");
    return false;
}

bool ff_meta_h266_insert(uint64_t h, uint64_t type, uint64_t tid,
                         uint64_t layer, uint64_t irap)
{
    MetadataJob *job = metadata_job(h);
    H266MetadataContext *ctx = job->bsf->priv_data;
    ctx->aud_nal = (H266RawAUD) {
        .nal_unit_header = { .nal_unit_type = VVC_AUD_NUT,
                             .nuh_layer_id = layer, .nuh_temporal_id_plus1 = tid },
        .aud_pic_type = type, .aud_irap_or_gdr_flag = irap,
    };
    int ret = ff_cbs_insert_unit_content(job->fragment, 0, VVC_AUD_NUT, &ctx->aud_nal, NULL);
    if (ret < 0)
        av_log(job->bsf, AV_LOG_ERROR, "Failed to insert AUD.\n");
    return metadata_result(job, ret);
}

static int h266_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                         CodedBitstreamFragment *pu)
{
    const H266MetadataContext *ctx = bsf->priv_data;
    MetadataJob job = { bsf, pkt, pu, AVERROR_INVALIDDATA };
    return vive_h266_metadata_delimiter((uintptr_t)&job, pu->nb_units, !!pkt, ctx->aud)
           ? 0 : job.error;
}
