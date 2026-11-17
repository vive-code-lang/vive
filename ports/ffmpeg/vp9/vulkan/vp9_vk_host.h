/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_vk.h"

typedef struct VP9VKRequest {
    AVCodecContext *avctx;
    const VP9SharedContext *s;
    const VP9Frame *current;
    VP9VulkanDecodePicture *picture;
    FFVulkanDecodeContext *decoder;
    int8_t names[STD_VIDEO_VP9_REFS_PER_FRAME];
} VP9VKRequest;

bool ff_vive_vp9_vk_reference(uint64_t handle, uint64_t index, uint64_t *owned, uint64_t *present, uint64_t *id)
{
    const VP9VKRequest *job = (const VP9VKRequest *)(uintptr_t)handle;
    const VP9Frame *f = &job->s->ref_frames[index];
    const VP9VulkanDecodePicture *p = f->hwaccel_picture_private;
    *owned = !!p;
    *present = !!f->tf.f;
    *id = p ? p->frame_id : 0;
    return true;
}

bool ff_vive_vp9_vk_identify(uint64_t handle, uint64_t id)
{
    VP9VKRequest *job = (VP9VKRequest *)(uintptr_t)handle;
    job->picture->frame_id = id;
    job->picture->frame_id_set = 1;
    return true;
}

bool ff_vive_vp9_vk_prepare(uint64_t handle, uint64_t index, uint64_t slot, uint64_t current,
                            uint64_t layer, uint64_t *status)
{
    VP9VKRequest *job = (VP9VKRequest *)(uintptr_t)handle;
    FFVulkanDecodePicture *vp = &job->picture->vp;
    const VP9Frame *f = current ? job->current : &job->s->ref_frames[index];
    VP9VulkanDecodePicture *p = f->hwaccel_picture_private;
    int rc = ff_vk_decode_prepare_frame(job->decoder, f->tf.f, &p->vp, current, job->decoder->dedicated_dpb);
    *status = (int64_t)rc;
    if (rc < 0) return true;
    VkVideoPictureResourceInfoKHR *resource = current ? &vp->ref : &vp->refs[slot];
    VkVideoReferenceSlotInfoKHR *entry = current ? &vp->ref_slot : &vp->ref_slots[slot];
    *resource = (VkVideoPictureResourceInfoKHR){
        .sType = VK_STRUCTURE_TYPE_VIDEO_PICTURE_RESOURCE_INFO_KHR,
        .codedExtent = { f->tf.f->width, f->tf.f->height }, .baseArrayLayer = layer,
        .imageViewBinding = p->vp.view.ref[0],
    };
    *entry = (VkVideoReferenceSlotInfoKHR){
        .sType = VK_STRUCTURE_TYPE_VIDEO_REFERENCE_SLOT_INFO_KHR, .slotIndex = p->frame_id,
        .pPictureResource = resource,
    };
    if (!current) job->picture->ref_src[slot] = f;
    return true;
}

bool ff_vive_vp9_vk_describe(uint64_t handle, uint64_t count)
{
    VP9VKRequest *job = (VP9VKRequest *)(uintptr_t)handle;
    const VP9Context *s = job->avctx->priv_data;
    const CodedBitstreamVP9Context *cbs = s->cbc->priv_data;
    const VP9RawFrameHeader *h = job->current->frame_header;
    const AVPixFmtDescriptor *format = av_pix_fmt_desc_get(job->avctx->sw_pix_fmt);
    VP9VulkanDecodePicture *p = job->picture;
    FFVulkanDecodePicture *vp = &p->vp;
    uint64_t profile, depth, interp, refs, modes, bias, tiles;
    if (!vive_vp9_vk_parameters(h->update_ref_delta, sizeof(h->update_ref_delta),
        h->update_mode_delta, sizeof(h->update_mode_delta), h->ref_frame_sign_bias, sizeof(h->ref_frame_sign_bias),
        h->profile_high_bit, h->profile_low_bit, h->ten_or_twelve_bit, h->is_filter_switchable,
        h->raw_interpolation_filter_type, s->s.h.uncompressed_header_size, s->s.h.compressed_header_size,
        &profile, &depth, &interp, &refs, &modes, &bias, &tiles)) return false;
    p->loop_filter = (StdVideoVP9LoopFilter){
        .flags = { .loop_filter_delta_enabled = h->loop_filter_delta_enabled,
                   .loop_filter_delta_update = h->loop_filter_delta_update },
        .loop_filter_level = h->loop_filter_level, .loop_filter_sharpness = h->loop_filter_sharpness,
        .update_ref_delta = refs, .update_mode_delta = modes,
    };
    memcpy(p->loop_filter.loop_filter_ref_deltas, cbs->loop_filter_ref_deltas, sizeof(p->loop_filter.loop_filter_ref_deltas));
    memcpy(p->loop_filter.loop_filter_mode_deltas, cbs->loop_filter_mode_deltas, sizeof(p->loop_filter.loop_filter_mode_deltas));
    p->segmentation = (StdVideoVP9Segmentation){ .flags = {
        .segmentation_update_map = h->segmentation_update_map, .segmentation_temporal_update = h->segmentation_temporal_update,
        .segmentation_update_data = h->segmentation_update_data, .segmentation_abs_or_delta_update = h->segmentation_abs_or_delta_update,
    } };
    if (!vive_vp9_vk_segments((const uint8_t *)cbs->feature_enabled, sizeof(cbs->feature_enabled),
        (const uint8_t *)cbs->feature_sign, sizeof(cbs->feature_sign), (const uint8_t *)cbs->feature_value, sizeof(cbs->feature_value),
        cbs->segmentation_tree_probs, sizeof(cbs->segmentation_tree_probs), cbs->segmentation_pred_prob, sizeof(cbs->segmentation_pred_prob),
        p->segmentation.FeatureEnabled, sizeof(p->segmentation.FeatureEnabled),
        (uint8_t *)p->segmentation.FeatureData, sizeof(p->segmentation.FeatureData),
        p->segmentation.segmentation_tree_probs, sizeof(p->segmentation.segmentation_tree_probs),
        p->segmentation.segmentation_pred_prob, sizeof(p->segmentation.segmentation_pred_prob), HAVE_BIGENDIAN)) return false;
    p->color_config = (StdVideoVP9ColorConfig){
        .flags = { .color_range = h->color_range }, .BitDepth = depth, .color_space = h->color_space,
        .subsampling_x = format->log2_chroma_w, .subsampling_y = format->log2_chroma_h,
    };
    p->std_pic_info = (StdVideoDecodeVP9PictureInfo){
        .flags = { .error_resilient_mode = h->error_resilient_mode, .intra_only = h->intra_only,
                   .allow_high_precision_mv = h->allow_high_precision_mv, .refresh_frame_context = h->refresh_frame_context,
                   .frame_parallel_decoding_mode = h->frame_parallel_decoding_mode, .segmentation_enabled = h->segmentation_enabled,
                   .show_frame = !s->s.h.invisible, .UsePrevFrameMvs = s->s.h.use_last_frame_mvs },
        .profile = profile, .frame_type = h->frame_type, .frame_context_idx = h->frame_context_idx,
        .reset_frame_context = h->reset_frame_context, .refresh_frame_flags = h->refresh_frame_flags,
        .ref_frame_sign_bias_mask = bias, .interpolation_filter = interp, .base_q_idx = h->base_q_idx,
        .delta_q_y_dc = h->delta_q_y_dc, .delta_q_uv_dc = h->delta_q_uv_dc, .delta_q_uv_ac = h->delta_q_uv_ac,
        .tile_cols_log2 = h->tile_cols_log2, .tile_rows_log2 = h->tile_rows_log2,
        .pColorConfig = &p->color_config, .pLoopFilter = &p->loop_filter, .pSegmentation = &p->segmentation,
    };
    p->vp9_pic_info = (VkVideoDecodeVP9PictureInfoKHR){
        .sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_VP9_PICTURE_INFO_KHR, .pStdPictureInfo = &p->std_pic_info,
        .compressedHeaderOffset = s->s.h.uncompressed_header_size, .tilesOffset = tiles,
        .referenceNameSlotIndices = { job->names[0], job->names[1], job->names[2] },
    };
    vp->decode_info = (VkVideoDecodeInfoKHR){
        .sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_INFO_KHR, .pNext = &p->vp9_pic_info,
        .pSetupReferenceSlot = &vp->ref_slot, .referenceSlotCount = count, .pReferenceSlots = vp->ref_slots,
        .dstPictureResource = { .sType = VK_STRUCTURE_TYPE_VIDEO_PICTURE_RESOURCE_INFO_KHR,
                                .codedExtent = { job->current->tf.f->width, job->current->tf.f->height },
                                .imageViewBinding = vp->view.out[0] },
    };
    p->dec = job->decoder;
    return true;
}

static int vk_vp9_start_frame(AVCodecContext *avctx, av_unused const AVBufferRef *buffer_ref,
                              av_unused const uint8_t *buffer, av_unused uint32_t size)
{
    const VP9SharedContext *s = avctx->priv_data;
    const VP9Frame *f = &s->frames[CUR_FRAME];
    VP9VulkanDecodePicture *p = f->hwaccel_picture_private;
    FFVulkanDecodeContext *dec = avctx->internal->hwaccel_priv_data;
    VP9VKRequest job = { .avctx = avctx, .s = s, .current = f, .picture = p, .decoder = dec };
    uint8_t bank[STD_VIDEO_VP9_NUM_REF_FRAMES];
    uint64_t status;
    av_assert0(vive_vp9_vk_start(f->frame_header->ref_frame_idx, sizeof(f->frame_header->ref_frame_idx),
               bank, sizeof(bank), (uint8_t *)job.names, sizeof(job.names), (uintptr_t)&job, p->frame_id_set,
               p->frame_id, dec->dedicated_dpb, dec->shared_ctx->common.layered_dpb, &status));
    return (int)status;
}

typedef struct VP9VKSubmission {
    AVCodecContext *avctx;
    const VP9Frame *current;
    VP9VulkanDecodePicture *picture;
    FFVulkanDecodePicture *pictures[STD_VIDEO_VP9_REFS_PER_FRAME];
    AVFrame *frames[STD_VIDEO_VP9_REFS_PER_FRAME];
} VP9VKSubmission;

bool ff_vive_vp9_vk_bind(uint64_t handle, uint64_t index)
{
    VP9VKSubmission *job = (VP9VKSubmission *)(uintptr_t)handle;
    const VP9Frame *src = job->picture->ref_src[index];
    VP9VulkanDecodePicture *p = src->hwaccel_picture_private;
    job->pictures[index] = &p->vp;
    job->frames[index] = src->tf.f;
    return true;
}

bool ff_vive_vp9_vk_submit(uint64_t handle, uint64_t *status)
{
    VP9VKSubmission *job = (VP9VKSubmission *)(uintptr_t)handle;
    FFVulkanDecodePicture *vp = &job->picture->vp;
    av_log(job->avctx, AV_LOG_VERBOSE, "Decoding frame, %zu bytes\n", vp->slices_size);
    *status = (int64_t)ff_vk_decode_frame(job->avctx, job->current->tf.f, vp, job->frames, job->pictures);
    return true;
}

static int vk_vp9_end_frame(AVCodecContext *avctx)
{
    const VP9SharedContext *s = avctx->priv_data;
    const VP9Frame *f = &s->frames[CUR_FRAME];
    VP9VKSubmission job = { .avctx = avctx, .current = f, .picture = f->hwaccel_picture_private };
    uint64_t status;
    av_assert0(vive_vp9_vk_finish((uintptr_t)&job, job.picture->vp.decode_info.referenceSlotCount, &status));
    return (int)status;
}
