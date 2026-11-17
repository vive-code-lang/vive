/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_enhancement_streams.h>

typedef struct {
    LCEVCMetadataContext *ctx;
    CodedBitstreamFragment *au;
    int error;
} LcevcFragment;

bool ff_vive_lcevc_position(uint64_t ref, uint64_t *position)
{
    LcevcFragment *job = (void *)(uintptr_t)ref;
    LCEVCRawProcessBlock *block = NULL;
    int i = ff_cbs_lcevc_find_process_block(job->ctx->common.output, job->au,
                                            LCEVC_PAYLOAD_TYPE_GLOBAL_CONFIG, &block);
    *position = i < 0 ? UINT64_MAX : (uint64_t)i;
    return true;
}

bool ff_vive_lcevc_add(uint64_t ref, uint64_t position, uint64_t presence,
                       uint64_t overscan, uint64_t format, uint64_t full,
                       uint64_t primaries, uint64_t transfer, uint64_t matrix,
                       uint64_t chroma)
{
    LcevcFragment *job = (void *)(uintptr_t)ref;
    LCEVCRawAdditionalInfo *ai = &job->ctx->ai;
    *ai = (LCEVCRawAdditionalInfo) {
        .additional_info_type = LCEVC_ADDITIONAL_INFO_TYPE_VUI,
        .vui = {
            .overscan_info_present_flag = !!(presence & 1),
            .overscan_appropriate_flag = overscan,
            .video_signal_type_present_flag = !!(presence & 2),
            .video_format = format, .video_full_range_flag = full,
            .colour_description_present_flag = !!(presence & 4),
            .colour_primaries = primaries, .transfer_characteristics = transfer,
            .matrix_coefficients = matrix,
            .chroma_loc_info_present_flag = !!(presence & 8),
            .chroma_sample_loc_type_top_field = chroma,
        },
    };
    job->error = ff_cbs_lcevc_add_process_block(job->ctx->common.output, job->au,
                                               position, LCEVC_PAYLOAD_TYPE_ADDITIONAL_INFO,
                                               ai, NULL);
    return job->error >= 0;
}

bool ff_vive_lcevc_delete(uint64_t ref)
{
    LcevcFragment *job = (void *)(uintptr_t)ref;
    ff_cbs_lcevc_delete_process_block_type(job->ctx->common.output, job->au,
                                           LCEVC_PAYLOAD_TYPE_FILLER);
    return true;
}

static int lcevc_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                          CodedBitstreamFragment *au)
{
    LCEVCMetadataContext *s = bsf->priv_data;
    LcevcFragment job = { s, au, AVERROR_BUG };
    return vive_enh_lcevc_fragment((uintptr_t)&job, s->overscan_appropriate_flag,
                                  s->video_format, s->video_full_range_flag,
                                  s->colour_primaries, s->transfer_characteristics,
                                  s->matrix_coefficients, s->chroma_sample_loc_type,
                                  s->delete_filler) ? 0 : job.error;
}
