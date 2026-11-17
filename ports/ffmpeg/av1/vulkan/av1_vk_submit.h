/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveVkAV1Tiles {
    AVCodecContext *avctx;
    const AV1DecContext *s;
    AV1VulkanDecodePicture *picture;
    const uint8_t *packet;
} ViveVkAV1Tiles;

bool ff_vive_av1_vk_tile(uint64_t key, uint64_t index, uint64_t *result)
{
    ViveVkAV1Tiles *j = (void *)(uintptr_t)key;
    const TileGroupInfo *tile = &j->s->tile_group_info[index];
    VkVideoDecodeAV1PictureInfoKHR *info = &j->picture->av1_pic_info;
    j->picture->tile_sizes[info->tileCount] = tile->tile_size;
    *result = ff_vk_decode_add_slice(j->avctx, &j->picture->vp,
                                     j->packet + tile->tile_offset, tile->tile_size, 0,
                                     &info->tileCount, &info->pTileOffsets);
    return true;
}

static int vk_av1_decode_slice(AVCodecContext *avctx, const uint8_t *data, uint32_t size)
{
    const AV1DecContext *s = avctx->priv_data;
    AV1VulkanDecodePicture *p = s->cur_frame.hwaccel_picture_private;
    ViveVkAV1Tiles j = { avctx, s, p, data };
    uint64_t status;
    if (!vive_av1_vk_slice((uintptr_t)&j, s->tg_start, s->tg_end, p->av1_pic_info.tileCount,
                           FF_ARRAY_ELEMS(p->tile_sizes), AVERROR(ENOSYS), &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

typedef struct ViveVkAV1End {
    AVCodecContext *avctx;
    const AV1DecContext *s;
    FFVulkanDecodeContext *dec;
    AV1VulkanDecodePicture *picture;
    FFVulkanDecodePicture *rvp[AV1_NUM_REF_FRAMES];
    AVFrame *rav[AV1_NUM_REF_FRAMES];
#ifdef VK_KHR_video_maintenance2
    StdVideoAV1SequenceHeader sequence;
    StdVideoAV1TimingInfo timing;
    StdVideoAV1ColorConfig color;
    VkVideoDecodeAV1InlineSessionParametersInfoKHR parameters;
#endif
} ViveVkAV1End;

bool ff_vive_av1_vk_inline(uint64_t key)
{
#ifdef VK_KHR_video_maintenance2
    ViveVkAV1End *j = (void *)(uintptr_t)key;
    vk_av1_params_fill(j->avctx, &j->timing, &j->color, &j->sequence);
    j->parameters = (VkVideoDecodeAV1InlineSessionParametersInfoKHR) {
        .sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_AV1_INLINE_SESSION_PARAMETERS_INFO_KHR,
        .pStdSequenceHeader = &j->sequence,
    };
    j->picture->av1_pic_info.pNext = &j->parameters;
#endif
    return true;
}

bool ff_vive_av1_vk_params(uint64_t key, uint64_t *result)
{
    ViveVkAV1End *j = (void *)(uintptr_t)key;
    *result = vk_av1_create_params(j->avctx, &j->dec->session_params, j->picture);
    return true;
}

bool ff_vive_av1_vk_collect(uint64_t key, uint64_t index)
{
    ViveVkAV1End *j = (void *)(uintptr_t)key;
    const AV1Frame *ref = j->picture->ref_src[index];
    AV1VulkanDecodePicture *picture = ref->hwaccel_picture_private;
    j->rvp[index] = &picture->vp;
    j->rav[index] = ref->f;
    return true;
}

bool ff_vive_av1_vk_submit(uint64_t key, uint64_t *result)
{
    ViveVkAV1End *j = (void *)(uintptr_t)key;
    FFVulkanDecodePicture *vp = &j->picture->vp;
    av_log(j->avctx, AV_LOG_DEBUG, "Decoding frame, %zu bytes, %i tiles\n",
           vp->slices_size, j->picture->av1_pic_info.tileCount);
    *result = ff_vk_decode_frame(j->avctx, j->s->cur_frame.f, vp, j->rav, j->rvp);
    return true;
}

static int vk_av1_end_frame(AVCodecContext *avctx)
{
    const AV1DecContext *s = avctx->priv_data;
    FFVulkanDecodeContext *dec = avctx->internal->hwaccel_priv_data;
    AV1VulkanDecodePicture *p = s->cur_frame.hwaccel_picture_private;
    ViveVkAV1End j = { .avctx = avctx, .s = s, .dec = dec, .picture = p };
    uint64_t status;
    if (!vive_av1_vk_end((uintptr_t)&j, !!(dec->shared_ctx->s.extensions & FF_VK_EXT_VIDEO_MAINTENANCE_2),
                         !!dec->session_params, p->av1_pic_info.tileCount,
                         p->vp.decode_info.referenceSlotCount, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
